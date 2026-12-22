/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Incomplete Cubic Elliptic Integral Reductions and Trigonometric Cubic Roots

This module develops closed-form reductions of incomplete cubic elliptic integrals of the first,
second, and third kinds in terms of Legendre's incomplete elliptic integrals
`TauCeti.Real.legendreF`, `TauCeti.Real.legendreE`, and `TauCeti.Real.legendrePi`, together with
trigonometric root ordering and Vieta identities for depressed real cubics with three distinct
real roots:

1. **Trigonometric cubic roots**: ordering, pairwise differences (`√3 * sin (...)`), and
   elementary symmetric identities for `cos (η / 3 + 2 * π / 3)`, `cos (η / 3 - 2 * π / 3)`, and
   `cos (η / 3)` when `η ∈ (0, π)`.
2. **Elliptic amplitude and modulus**: `Real.ellipticAmplitude` and `Real.ellipticModulus`,
   together with boundary values, continuity on `[a, ∞)`, `sin ^ 2` evaluation, and explicit
   `HasDerivAt` formulas on `(a, ∞)`.
3. **Incomplete cubic primitives and interval integrals**:
   - `Real.intervalIntegral_inv_sqrt_cubic`: reduction of
     `∫ z in a..x, 1 / √((z - a) * (z - b) * (z - c))` to `legendreF`.
   - `Real.intervalIntegral_self_div_sqrt_cubic`: reduction of
     `∫ z in a..x, z / √((z - a) * (z - b) * (z - c))` to `legendreE` and `legendreF`.
   - `Real.intervalIntegral_inv_sub_mul_sqrt_cubic`: single-pole reduction of
     `∫ z in a..x, 1 / ((z - p) * √((z - a) * (z - b) * (z - c)))` (`p < a`, `p ≠ b`) to
     `legendreF` and `legendrePi`.
   - `Real.intervalIntegral_inv_sq_sub_mul_sqrt_cubic`: quadratic denominator reduction of
     `∫ z in a..x, 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c)))`.
   - `Real.intervalIntegral_sq_div_linear_mul_sqrt_cubic`: quadratic numerator and
     bilinear denominator reduction of
     `∫ z in a₁..x, z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))`.

## Main declarations

* `Real.cos_add_two_pi_div_three_lt_cos_sub`, `Real.cos_sub_two_pi_div_three_lt_cos`,
  `Real.sin_pi_div_three_sub_div_sin_add_lt_one`: trigonometric cubic root bounds.
* `Real.ellipticAmplitude`, `Real.ellipticModulus`, `Real.hasDerivAt_ellipticAmplitude`,
  `Real.continuousOn_ellipticAmplitude`: amplitude and modulus definitions and calculus API.
* `Real.ellipticCubicPrim1`, `Real.ellipticCubicPrim2`, `Real.ellipticCubicPrimPole`,
  `Real.ellipticCubicPrimQuad`, `Real.ellipticCubicPrimSqBilinear`: explicit antiderivatives on
  `[a, ∞)`.
* `Real.intervalIntegral_inv_sqrt_cubic`, `Real.intervalIntegral_self_div_sqrt_cubic`,
  `Real.intervalIntegral_inv_sub_mul_sqrt_cubic`,
  `Real.intervalIntegral_inv_sq_sub_mul_sqrt_cubic`,
  `Real.intervalIntegral_sq_div_linear_mul_sqrt_cubic`: incomplete cubic elliptic integral
  identities.

## References

* Yekun Yang, Xiao Zhang, *Geodesics on metrics of Eguchi-Hanson type*, arXiv:2305.18621 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace Real

open Filter MeasureTheory intervalIntegral Set TauCeti.Real
open scoped Topology

/-! ### Trigonometric Root Identities for Real Cubics -/

/-- For `η ∈ (0, π)`, `cos (η / 3 + 2 * π / 3) < cos (η / 3 - 2 * π / 3)`. -/
theorem cos_add_two_pi_div_three_lt_cos_sub {η : ℝ} (h0 : 0 < η) (hpi : η < π) :
    cos (η / 3 + 2 * π / 3) < cos (η / 3 - 2 * π / 3) := by
  have hcos : cos (η / 3 - 2 * π / 3) = cos (2 * π / 3 - η / 3) := by
    rw [← cos_neg]; congr 1; ring
  rw [hcos]
  exact strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- For `η ∈ (0, π)`, `cos (η / 3 - 2 * π / 3) < cos (η / 3)`. -/
theorem cos_sub_two_pi_div_three_lt_cos {η : ℝ} (h0 : 0 < η) (hpi : η < π) :
    cos (η / 3 - 2 * π / 3) < cos (η / 3) := by
  have hcos : cos (η / 3 - 2 * π / 3) = cos (2 * π / 3 - η / 3) := by
    rw [← cos_neg]; congr 1; ring
  rw [hcos]
  exact strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma cos_two_pi_div_three_eq : cos (2 * π / 3) = -1 / 2 := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three_eq : sin (2 * π / 3) = √3 / 2 := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- Difference identity `cos (η / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3 + π / 3)`. -/
theorem cos_div_three_sub_cos_add_two_pi_div_three (η : ℝ) :
    cos (η / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3 + π / 3) := by
  have hsq : (√3) ^ 2 = (3 : ℝ) := by norm_num
  rw [cos_add, sin_add, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq, cos_pi_div_three,
    sin_pi_div_three]
  calc
    cos (η / 3) - (cos (η / 3) * (-1 / 2) - sin (η / 3) * (√3 / 2))
      = (3 / 2) * cos (η / 3) + √3 * (1 / 2) * sin (η / 3) := by ring
    _ = ((√3) ^ 2 / 2) * cos (η / 3) + √3 * (1 / 2) * sin (η / 3) := by rw [hsq]
    _ = √3 * (sin (η / 3) * (1 / 2) + cos (η / 3) * (√3 / 2)) := by ring

/-- Difference identity `cos (η / 3) - cos (η / 3 - 2 * π / 3) = √3 * sin (π / 3 - η / 3)`. -/
theorem cos_div_three_sub_cos_sub_two_pi_div_three (η : ℝ) :
    cos (η / 3) - cos (η / 3 - 2 * π / 3) = √3 * sin (π / 3 - η / 3) := by
  have hsq : (√3) ^ 2 = (3 : ℝ) := by norm_num
  rw [cos_sub, sin_sub, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq, cos_pi_div_three,
    sin_pi_div_three]
  calc
    cos (η / 3) - (cos (η / 3) * (-1 / 2) + sin (η / 3) * (√3 / 2))
      = (3 / 2) * cos (η / 3) - √3 * (1 / 2) * sin (η / 3) := by ring
    _ = ((√3) ^ 2 / 2) * cos (η / 3) - √3 * (1 / 2) * sin (η / 3) := by rw [hsq]
    _ = √3 * ((√3 / 2) * cos (η / 3) - (1 / 2) * sin (η / 3)) := by ring

/-- Difference identity
`cos (η / 3 - 2 * π / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3)`. -/
theorem cos_sub_two_pi_div_three_sub_cos_add_two_pi_div_three (η : ℝ) :
    cos (η / 3 - 2 * π / 3) - cos (η / 3 + 2 * π / 3) = √3 * sin (η / 3) := by
  rw [cos_sub, cos_add, sin_two_pi_div_three_eq]
  ring

/-- Zero-sum identity for the three trigonometric cubic roots. -/
theorem cos_div_three_add_cos_sub_add_cos_add (η : ℝ) :
    cos (η / 3) + cos (η / 3 - 2 * π / 3) + cos (η / 3 + 2 * π / 3) = 0 := by
  rw [cos_sub, cos_add, cos_two_pi_div_three_eq]
  ring

/-- Quadratic elementary symmetric identity for the three trigonometric cubic roots. -/
theorem cos_div_three_mul_cos_sub_add (η : ℝ) :
    cos (η / 3) * cos (η / 3 - 2 * π / 3) +
        cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3) +
        cos (η / 3 + 2 * π / 3) * cos (η / 3) = -3 / 4 := by
  rw [cos_sub, cos_add, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
  calc
    cos (η / 3) * (cos (η / 3) * (-1 / 2) + sin (η / 3) * (√3 / 2)) +
        (cos (η / 3) * (-1 / 2) + sin (η / 3) * (√3 / 2)) *
          (cos (η / 3) * (-1 / 2) - sin (η / 3) * (√3 / 2)) +
        (cos (η / 3) * (-1 / 2) - sin (η / 3) * (√3 / 2)) * cos (η / 3)
      = -3 / 4 * (cos (η / 3) ^ 2 + (√3) ^ 2 / 3 * sin (η / 3) ^ 2) := by ring
    _ = -3 / 4 * (cos (η / 3) ^ 2 + sin (η / 3) ^ 2) := by norm_num
    _ = -3 / 4 := by rw [cos_sq_add_sin_sq]; ring

/-- Triple-product identity for the three trigonometric cubic roots. -/
theorem cos_div_three_mul_cos_sub_mul_cos_add (η : ℝ) :
    cos (η / 3) * cos (η / 3 - 2 * π / 3) * cos (η / 3 + 2 * π / 3) = cos η / 4 := by
  have htri : cos η = 4 * cos (η / 3) ^ 3 - 3 * cos (η / 3) := by
    have h := cos_three_mul (η / 3)
    have h3 : 3 * (η / 3) = η := by ring
    rw [h3] at h
    exact h
  rw [cos_sub, cos_add, cos_two_pi_div_three_eq, sin_two_pi_div_three_eq, htri]
  have hsq : (√3) ^ 2 = (3 : ℝ) := by norm_num
  calc
    cos (η / 3) * (cos (η / 3) * (-1 / 2) + sin (η / 3) * (√3 / 2)) *
        (cos (η / 3) * (-1 / 2) - sin (η / 3) * (√3 / 2))
      = cos (η / 3) * (1 / 4 * cos (η / 3) ^ 2 - (√3) ^ 2 / 4 * sin (η / 3) ^ 2) := by ring
    _ = cos (η / 3) * (1 / 4 * cos (η / 3) ^ 2 - 3 / 4 * (1 - cos (η / 3) ^ 2)) := by
      rw [hsq, sin_sq]
    _ = (4 * cos (η / 3) ^ 3 - 3 * cos (η / 3)) / 4 := by ring

/-- For `η ∈ (0, π)`, the elliptic parameter `sin (π / 3 - η / 3) / sin (η / 3 + π / 3)` is
strictly positive. -/
theorem sin_pi_div_three_sub_div_sin_add_pos {η : ℝ} (h0 : 0 < η) (hpi : η < π) :
    0 < sin (π / 3 - η / 3) / sin (η / 3 + π / 3) := by
  have hs1 : 0 < sin (π / 3 - η / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < sin (η / 3 + π / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact div_pos hs1 hs2

/-- For `η ∈ (0, π)`, the elliptic parameter `sin (π / 3 - η / 3) / sin (η / 3 + π / 3)` is
strictly less than `1`. -/
theorem sin_pi_div_three_sub_div_sin_add_lt_one {η : ℝ} (h0 : 0 < η) (hpi : η < π) :
    sin (π / 3 - η / 3) / sin (η / 3 + π / 3) < 1 := by
  have hs2 : 0 < sin (η / 3 + π / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_lt_one hs2]
  have h1 := cos_add_two_pi_div_three_lt_cos_sub h0 hpi
  have h2 := cos_sub_two_pi_div_three_lt_cos h0 hpi
  have hd1 := cos_div_three_sub_cos_add_two_pi_div_three η
  have hd2 := cos_div_three_sub_cos_sub_two_pi_div_three η
  have hsqrt : (0 : ℝ) < √3 := by positivity
  nlinarith

/-! ### Modulus-Square Invariance for Legendre Integrals -/

/-- `legendreF φ k` depends on `k` only through `k ^ 2`. -/
theorem legendreF_eq_of_sq_eq {φ k₁ k₂ : ℝ} (hk : k₁ ^ 2 = k₂ ^ 2) :
    legendreF φ k₁ = legendreF φ k₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with rfl | rfl
  · rfl
  · exact legendreF_neg_modulus φ k₂

/-- `legendreE φ k` depends on `k` only through `k ^ 2`. -/
theorem legendreE_eq_of_sq_eq {φ k₁ k₂ : ℝ} (hk : k₁ ^ 2 = k₂ ^ 2) :
    legendreE φ k₁ = legendreE φ k₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with rfl | rfl
  · rfl
  · exact legendreE_neg_modulus φ k₂

/-- `legendrePi φ k α2` depends on `k` only through `k ^ 2`. -/
theorem legendrePi_eq_of_sq_eq {φ k₁ k₂ α2 : ℝ} (hk : k₁ ^ 2 = k₂ ^ 2) :
    legendrePi φ k₁ α2 = legendrePi φ k₂ α2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with rfl | rfl
  · rfl
  · exact legendrePi_neg_modulus φ k₂ α2

/-! ### Elliptic Amplitude and Modulus -/

/-- Elliptic amplitude `arcsin √((x - a) / (x - b))` for cubic reductions over `[a, x]`. -/
def ellipticAmplitude (x a b : ℝ) : ℝ :=
  arcsin √((x - a) / (x - b))

/-- Unfolding lemma for `ellipticAmplitude`. -/
theorem ellipticAmplitude_def (x a b : ℝ) :
    ellipticAmplitude x a b = arcsin √((x - a) / (x - b)) := (rfl)

/-- At the lower endpoint `x = a`, the elliptic amplitude vanishes. -/
@[simp]
theorem ellipticAmplitude_self (a b : ℝ) : ellipticAmplitude a a b = 0 := by
  simp [ellipticAmplitude_def]

/-- Elliptic modulus `√((b - c) / (a - c))` associated with roots `a > b > c`. -/
def ellipticModulus (a b c : ℝ) : ℝ :=
  √((b - c) / (a - c))

/-- Unfolding lemma for `ellipticModulus`. -/
theorem ellipticModulus_def (a b c : ℝ) :
    ellipticModulus a b c = √((b - c) / (a - c)) := (rfl)

/-- The square of `ellipticModulus a b c` is `(b - c) / (a - c)` when `c ≤ b` and `c < a`. -/
theorem ellipticModulus_sq {a b c : ℝ} (hcb : c ≤ b) (hca : c < a) :
    ellipticModulus a b c ^ 2 = (b - c) / (a - c) :=
  sq_sqrt (div_nonneg (sub_nonneg.mpr hcb) (sub_pos.mpr hca).le)

/-- For `a > b > c`, the elliptic modulus satisfies `k ^ 2 < 1`. -/
theorem ellipticModulus_sq_lt_one {a b c : ℝ} (hab : b < a) (hbc : c < b) :
    ellipticModulus a b c ^ 2 < 1 := by
  rw [ellipticModulus_sq hbc.le (hbc.trans hab), div_lt_one (sub_pos.mpr (hbc.trans hab))]
  linarith

/-- For `a > b > c`, the elliptic modulus is strictly positive. -/
theorem ellipticModulus_pos {a b c : ℝ} (hab : b < a) (hbc : c < b) :
    0 < ellipticModulus a b c :=
  sqrt_pos.mpr (div_pos (sub_pos.mpr hbc) (sub_pos.mpr (hbc.trans hab)))

/-- `ellipticAmplitude · a b` is continuous on `[a, ∞)` when `b < a`. -/
theorem continuousOn_ellipticAmplitude {a b : ℝ} (hba : b < a) :
    ContinuousOn (ellipticAmplitude · a b) (Ici a) := by
  unfold ellipticAmplitude
  refine continuous_arcsin.comp_continuousOn (continuous_sqrt.comp_continuousOn ?_)
  refine (continuous_id.sub continuous_const).continuousOn.div
    (continuous_id.sub continuous_const).continuousOn fun z hz ↦ ?_
  linarith [mem_Ici.mp hz]

/-- For `z ≥ a > b`, `sin (ellipticAmplitude z a b) = √((z - a) / (z - b))`. -/
theorem sin_ellipticAmplitude {z a b : ℝ} (haz : a ≤ z) (hba : b < a) :
    sin (ellipticAmplitude z a b) = √((z - a) / (z - b)) := by
  have hzb : 0 < z - b := by linarith
  have h0 : 0 ≤ √((z - a) / (z - b)) := sqrt_nonneg _
  have h1 : √((z - a) / (z - b)) ≤ 1 := by
    rw [sqrt_le_one, div_le_one hzb]
    linarith
  exact sin_arcsin (by linarith) h1

/-- For `z ≥ a > b`, `sin (ellipticAmplitude z a b) ^ 2 = (z - a) / (z - b)`. -/
theorem sin_sq_ellipticAmplitude {z a b : ℝ} (haz : a ≤ z) (hba : b < a) :
    sin (ellipticAmplitude z a b) ^ 2 = (z - a) / (z - b) := by
  rw [sin_ellipticAmplitude haz hba]
  exact sq_sqrt (div_nonneg (sub_nonneg.mpr haz) (by linarith))

/-- For `z > a > b`, `1 - ellipticModulus a b c ^ 2 * sin (ellipticAmplitude z a b) ^ 2` simplifies
to `((a - b) * (z - c)) / ((a - c) * (z - b))`. -/
theorem one_sub_ellipticModulus_sq_mul_sin_sq {z a b c : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) :
    1 - ellipticModulus a b c ^ 2 * sin (ellipticAmplitude z a b) ^ 2 =
      ((a - b) * (z - c)) / ((a - c) * (z - b)) := by
  rw [ellipticModulus_sq hcb.le (hcb.trans hba), sin_sq_ellipticAmplitude haz.le hba]
  have hac : a - c ≠ 0 := by linarith
  have hzb : z - b ≠ 0 := by linarith
  field_simp
  ring

/-- Derivative of `z ↦ ellipticAmplitude z a b` for `z > a > b`. -/
theorem hasDerivAt_ellipticAmplitude {z a b : ℝ} (haz : a < z) (hba : b < a) :
    HasDerivAt (ellipticAmplitude · a b) (√(a - b) / (2 * (z - b) * √(z - a))) z := by
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have hza_pos : 0 < z - a := sub_pos.mpr haz
  have hzb_pos : 0 < z - b := by linarith
  have hu_pos : 0 < (z - a) / (z - b) := div_pos hza_pos hzb_pos
  have hu_lt : (z - a) / (z - b) < 1 := (div_lt_one hzb_pos).mpr (by linarith)
  have hwa : HasDerivAt (fun w : ℝ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hwb : HasDerivAt (fun w : ℝ ↦ w - b) 1 z := (hasDerivAt_id z).sub_const b
  have hu_deriv : HasDerivAt (fun w : ℝ ↦ (w - a) / (w - b)) ((a - b) / (z - b) ^ 2) z := by
    refine (hwa.div hwb hzb_pos.ne').congr_deriv ?_
    ring
  have hs_deriv : HasDerivAt (fun w : ℝ ↦ √((w - a) / (w - b)))
      (1 / (2 * √((z - a) / (z - b))) * ((a - b) / (z - b) ^ 2)) z :=
    (hasDerivAt_sqrt hu_pos.ne').comp z hu_deriv
  have hs_sq : (√((z - a) / (z - b))) ^ 2 = (z - a) / (z - b) := sq_sqrt hu_pos.le
  have harc : HasDerivAt (ellipticAmplitude · a b)
      (1 / √(1 - (√((z - a) / (z - b))) ^ 2) *
        (1 / (2 * √((z - a) / (z - b))) * ((a - b) / (z - b) ^ 2))) z :=
    (hasDerivAt_arcsin (by linarith [sqrt_nonneg ((z - a) / (z - b))])
      (by nlinarith [hs_sq, sqrt_nonneg ((z - a) / (z - b))])).comp z hs_deriv
  refine harc.congr_deriv ?_
  have h1 : √(1 - (√((z - a) / (z - b))) ^ 2) = √(a - b) / √(z - b) := by
    rw [hs_sq]
    have heq : 1 - (z - a) / (z - b) = (a - b) / (z - b) := by
      field_simp
      ring
    rw [heq, sqrt_div hab_pos.le]
  have h2 : √((z - a) / (z - b)) = √(z - a) / √(z - b) := sqrt_div hza_pos.le (z - b)
  rw [h1, h2]
  have hs1 : √(a - b) ≠ 0 := (sqrt_pos.mpr hab_pos).ne'
  have hs2 : √(z - a) ≠ 0 := (sqrt_pos.mpr hza_pos).ne'
  have hs3 : √(z - b) ≠ 0 := (sqrt_pos.mpr hzb_pos).ne'
  have hsqb : √(z - b) ^ 2 = z - b := sq_sqrt hzb_pos.le
  have hsqab : √(a - b) ^ 2 = a - b := sq_sqrt hab_pos.le
  field_simp
  rw [hsqb, hsqab]

private lemma sqrt_one_sub_sq_mul_sin_sq {z a b c k : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    √(1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2) =
      (√(a - b) * √(z - c)) / (√(a - c) * √(z - b)) := by
  have hk_mod : k ^ 2 = ellipticModulus a b c ^ 2 := by
    rw [hk, ellipticModulus_sq hcb.le (hcb.trans hba)]
  have hsin : 1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2 =
      ((a - b) * (z - c)) / ((a - c) * (z - b)) := by
    rw [hk_mod]
    exact one_sub_ellipticModulus_sq_mul_sin_sq haz hba hcb
  rw [hsin, sqrt_div (mul_nonneg (sub_pos.mpr hba).le (by linarith)),
    sqrt_mul (sub_pos.mpr hba).le, sqrt_mul (sub_pos.mpr (hcb.trans hba)).le]

private lemma sqrt_cubic_mul {z a b c : ℝ} (haz : a < z) (hba : b < a) :
    √((z - a) * (z - b) * (z - c)) = √(z - a) * √(z - b) * √(z - c) := by
  rw [sqrt_mul (mul_nonneg (sub_pos.mpr haz).le (by linarith)),
    sqrt_mul (sub_pos.mpr haz).le]

/-! ### Explicit Primitives and Incomplete Cubic Integrals -/

/-- Explicit antiderivative for the incomplete cubic elliptic integral of the first kind. -/
def ellipticCubicPrim1 (a b c k z : ℝ) : ℝ :=
  (2 / √(a - c)) * legendreF (ellipticAmplitude z a b) k

/-- Unfolding lemma for `ellipticCubicPrim1`. -/
theorem ellipticCubicPrim1_def (a b c k z : ℝ) :
    ellipticCubicPrim1 a b c k z = (2 / √(a - c)) * legendreF (ellipticAmplitude z a b) k := (rfl)

/-- At `z = a`, `ellipticCubicPrim1` vanishes. -/
@[simp]
theorem ellipticCubicPrim1_self (a b c k : ℝ) : ellipticCubicPrim1 a b c k a = 0 := by
  simp [ellipticCubicPrim1_def]

/-- `ellipticCubicPrim1` is continuous on `[a, ∞)` when `b < a` and `k ^ 2 < 1`. -/
theorem continuousOn_ellipticCubicPrim1 {a b : ℝ} (hba : b < a) (c : ℝ) {k : ℝ}
    (hk : k ^ 2 < 1) :
    ContinuousOn (ellipticCubicPrim1 a b c k) (Ici a) :=
  continuousOn_const.mul ((continuous_legendreF hk).comp_continuousOn
    (continuousOn_ellipticAmplitude hba))

private lemma sqrt_ne_of_pos {x : ℝ} (hx : 0 < x) : √x ≠ 0 := (sqrt_pos.mpr hx).ne'

private lemma inv_sqrt_cubic_deriv_eq {a b c k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    (2 / √(a - c)) *
        ((1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2) ^ (-1 / 2 : ℝ) *
          (√(a - b) / (2 * (z - b) * √(z - a)))) =
      1 / √((z - a) * (z - b) * (z - c)) := by
  rw [legendreF_integrand_eq_inv_sqrt, sqrt_one_sub_sq_mul_sin_sq haz hba hcb hk,
    sqrt_cubic_mul haz hba, inv_div]
  have h1 : √(a - b) ≠ 0 ∧ √(a - c) ≠ 0 :=
    ⟨sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith)⟩
  have h2 : √(z - a) ≠ 0 ∧ √(z - b) ≠ 0 ∧ √(z - c) ≠ 0 :=
    ⟨sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith)⟩
  have hzb : z - b ≠ 0 := by linarith
  field_simp [h1.1, h1.2, h2.1, h2.2.1, h2.2.2, hzb]
  rw [sq_sqrt (by linarith : 0 ≤ z - b)]

/-- Derivative of `ellipticCubicPrim1` on `(a, ∞)`. -/
theorem hasDerivAt_ellipticCubicPrim1 {a b c k z : ℝ} (haz : a < z) (hba : b < a) (hcb : c < b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    HasDerivAt (ellipticCubicPrim1 a b c k) (1 / √((z - a) * (z - b) * (z - c))) z := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hF := (hasDerivAt_legendreF hk_lt (ellipticAmplitude z a b)).comp z
    (hasDerivAt_ellipticAmplitude haz hba)
  exact (hF.const_mul (2 / √(a - c))).congr_deriv (inv_sqrt_cubic_deriv_eq haz hba hcb hk)

/-- **Incomplete cubic integral of the first kind**:
for `x > a > b > c` and `k ^ 2 = (b - c) / (a - c)`,
`∫ z in a..x, 1 / √((z - a) * (z - b) * (z - c))` equals
`(2 / √(a - c)) * legendreF (ellipticAmplitude x a b) k`. -/
theorem intervalIntegral_inv_sqrt_cubic {a b c k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / √((z - a) * (z - b) * (z - c)) =
      (2 / √(a - c)) * legendreF (ellipticAmplitude x a b) k := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hderiv : ∀ z ∈ Ioo a x,
      HasDerivAt (ellipticCubicPrim1 a b c k) (1 / √((z - a) * (z - b) * (z - c))) z :=
    fun z hz ↦ hasDerivAt_ellipticCubicPrim1 hz.1 hba hcb hk
  have hcont : ContinuousOn (ellipticCubicPrim1 a b c k) (Icc a x) :=
    (continuousOn_ellipticCubicPrim1 hba c hk_lt).mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun z ↦ 1 / √((z - a) * (z - b) * (z - c))) volume a x :=
    intervalIntegrable_deriv_of_nonneg (by simpa [uIcc_of_le hax.le] using hcont)
      (by simpa [min_eq_left hax.le, max_eq_right hax.le] using hderiv)
      (fun z _ ↦ by positivity)
  have heq := integral_eq_sub_of_hasDerivAt_of_le hax.le hcont hderiv hint
  simpa [ellipticCubicPrim1_def] using heq

/-- Explicit antiderivative for `(z - a) / √((z - a) * (z - b) * (z - c))`. -/
def ellipticCubicPrim2Sub (a b c k z : ℝ) : ℝ :=
  2 * √((z - a) * (z - c)) / √(z - b) - 2 * √(a - c) * legendreE (ellipticAmplitude z a b) k

/-- Unfolding lemma for `ellipticCubicPrim2Sub`. -/
theorem ellipticCubicPrim2Sub_def (a b c k z : ℝ) :
    ellipticCubicPrim2Sub a b c k z =
      2 * √((z - a) * (z - c)) / √(z - b) - 2 * √(a - c) * legendreE (ellipticAmplitude z a b) k :=
  (rfl)

/-- At `z = a`, `ellipticCubicPrim2Sub` vanishes. -/
@[simp]
theorem ellipticCubicPrim2Sub_self (a b c k : ℝ) : ellipticCubicPrim2Sub a b c k a = 0 := by
  simp [ellipticCubicPrim2Sub_def]

/-- `ellipticCubicPrim2Sub` is continuous on `[a, ∞)` when `a > b`. -/
theorem continuousOn_ellipticCubicPrim2Sub {a b : ℝ} (hba : b < a) (c k : ℝ) :
    ContinuousOn (ellipticCubicPrim2Sub a b c k) (Ici a) := by
  unfold ellipticCubicPrim2Sub
  refine ContinuousOn.sub ?_ ?_
  · refine (continuous_const.mul (continuous_sqrt.comp ?_)).continuousOn.div
      (continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn ?_
    · exact (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
    · intro z hz
      exact (sqrt_pos.mpr (by linarith [mem_Ici.mp hz])).ne'
  · exact continuousOn_const.mul ((continuous_legendreE k).comp_continuousOn
      (continuousOn_ellipticAmplitude hba))

private lemma sub_div_sqrt_cubic_deriv_eq {a b c k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    (2 * (1 / (2 * √((z - a) * (z - c))) * ((z - a) + (z - c))) * √(z - b) -
        2 * √((z - a) * (z - c)) * (1 / (2 * √(z - b)) * 1)) / √(z - b) ^ 2 -
      2 * √(a - c) * ((1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2) ^ (1 / 2 : ℝ) *
        (√(a - b) / (2 * (z - b) * √(z - a)))) =
      (z - a) / √((z - a) * (z - b) * (z - c)) := by
  rw [← sqrt_eq_rpow, sqrt_one_sub_sq_mul_sin_sq haz hba hcb hk, sqrt_cubic_mul haz hba,
    sqrt_mul (by linarith : 0 ≤ z - a)]
  have hsac : √(a - c) ≠ 0 := sqrt_ne_of_pos (by linarith)
  have hsza : √(z - a) ≠ 0 := sqrt_ne_of_pos (by linarith)
  have hszb : √(z - b) ≠ 0 := sqrt_ne_of_pos (by linarith)
  have hszc : √(z - c) ≠ 0 := sqrt_ne_of_pos (by linarith)
  have hzb : z - b ≠ 0 := by linarith
  field_simp
  rw [sq_sqrt (by linarith : 0 ≤ z - a), sq_sqrt (by linarith : 0 ≤ z - b),
    sq_sqrt (by linarith : 0 ≤ z - c), sq_sqrt (by linarith : 0 ≤ a - b)]
  ring

/-- Derivative of `ellipticCubicPrim2Sub` on `(a, ∞)`. -/
theorem hasDerivAt_ellipticCubicPrim2Sub {a b c k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    HasDerivAt (ellipticCubicPrim2Sub a b c k)
      ((z - a) / √((z - a) * (z - b) * (z - c))) z := by
  have hprod_deriv : HasDerivAt (fun w : ℝ ↦ (w - a) * (w - c)) ((z - a) + (z - c)) z := by
    refine (((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const c)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hnum_deriv : HasDerivAt (fun w : ℝ ↦ 2 * √((w - a) * (w - c)))
      (2 * (1 / (2 * √((z - a) * (z - c))) * ((z - a) + (z - c)))) z :=
    ((hasDerivAt_sqrt (by nlinarith : (z - a) * (z - c) ≠ 0)).comp z hprod_deriv).const_mul 2
  have hden_deriv : HasDerivAt (fun w : ℝ ↦ √(w - b)) (1 / (2 * √(z - b)) * 1) z :=
    (hasDerivAt_sqrt (by linarith : z - b ≠ 0)).comp z ((hasDerivAt_id z).sub_const b)
  have hterm1 := hnum_deriv.div hden_deriv (sqrt_pos.mpr (by linarith)).ne'
  have hterm2 := ((hasDerivAt_legendreE k (ellipticAmplitude z a b)).comp z
    (hasDerivAt_ellipticAmplitude haz hba)).const_mul (2 * √(a - c))
  exact (hterm1.sub hterm2).congr_deriv (sub_div_sqrt_cubic_deriv_eq haz hba hcb hk)

/-- Explicit antiderivative for the incomplete cubic elliptic integral of the second kind. -/
def ellipticCubicPrim2 (a b c k z : ℝ) : ℝ :=
  ellipticCubicPrim2Sub a b c k z + a * ellipticCubicPrim1 a b c k z

/-- Unfolding lemma for `ellipticCubicPrim2`. -/
theorem ellipticCubicPrim2_def (a b c k z : ℝ) :
    ellipticCubicPrim2 a b c k z =
      2 * √((z - a) * (z - c)) / √(z - b) -
        2 * √(a - c) * legendreE (ellipticAmplitude z a b) k +
        (2 * a / √(a - c)) * legendreF (ellipticAmplitude z a b) k := by
  simp only [ellipticCubicPrim2, ellipticCubicPrim2Sub_def, ellipticCubicPrim1_def]
  ring

/-- At `z = a`, `ellipticCubicPrim2` vanishes. -/
@[simp]
theorem ellipticCubicPrim2_self (a b c k : ℝ) : ellipticCubicPrim2 a b c k a = 0 := by
  simp [ellipticCubicPrim2]

/-- `ellipticCubicPrim2` is continuous on `[a, ∞)` when `b < a` and `k ^ 2 < 1`. -/
theorem continuousOn_ellipticCubicPrim2 {a b : ℝ} (hba : b < a) (c : ℝ) {k : ℝ}
    (hk : k ^ 2 < 1) :
    ContinuousOn (ellipticCubicPrim2 a b c k) (Ici a) :=
  (continuousOn_ellipticCubicPrim2Sub hba c k).add
    (continuousOn_const.mul (continuousOn_ellipticCubicPrim1 hba c hk))

/-- Derivative of `ellipticCubicPrim2` on `(a, ∞)`. -/
theorem hasDerivAt_ellipticCubicPrim2 {a b c k z : ℝ} (haz : a < z) (hba : b < a) (hcb : c < b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    HasDerivAt (ellipticCubicPrim2 a b c k) (z / √((z - a) * (z - b) * (z - c))) z := by
  have h1 := hasDerivAt_ellipticCubicPrim2Sub haz hba hcb hk
  have h2 := (hasDerivAt_ellipticCubicPrim1 haz hba hcb hk).const_mul a
  refine (h1.add h2).congr_deriv ?_
  ring

/-- **Incomplete cubic integral of the second kind**:
for `x > a > b > c` and `k ^ 2 = (b - c) / (a - c)`,
`∫ z in a..x, z / √((z - a) * (z - b) * (z - c))` equals
`2 * √((x - a) * (x - c)) / √(x - b) - 2 * √(a - c) * legendreE α k +
(2 * a / √(a - c)) * legendreF α k`
where `α = ellipticAmplitude x a b`. -/
theorem intervalIntegral_self_div_sqrt_cubic {a b c k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, z / √((z - a) * (z - b) * (z - c)) =
      2 * √((x - a) * (x - c)) / √(x - b) -
        2 * √(a - c) * legendreE (ellipticAmplitude x a b) k +
        (2 * a / √(a - c)) * legendreF (ellipticAmplitude x a b) k := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hderiv_sub : ∀ z ∈ Ioo a x,
      HasDerivAt (ellipticCubicPrim2Sub a b c k)
        ((z - a) / √((z - a) * (z - b) * (z - c))) z :=
    fun z hz ↦ hasDerivAt_ellipticCubicPrim2Sub hz.1 hba hcb hk
  have hcont_sub : ContinuousOn (ellipticCubicPrim2Sub a b c k) (Icc a x) :=
    (continuousOn_ellipticCubicPrim2Sub hba c k).mono Icc_subset_Ici_self
  have hint_sub : IntervalIntegrable
      (fun z ↦ (z - a) / √((z - a) * (z - b) * (z - c))) volume a x :=
    intervalIntegrable_deriv_of_nonneg
      (by simpa [uIcc_of_le hax.le] using hcont_sub)
      (by simpa [min_eq_left hax.le, max_eq_right hax.le] using hderiv_sub)
      (fun z hz ↦ div_nonneg (sub_nonneg.mpr
        (by rw [min_eq_left hax.le] at hz; exact hz.1.le)) (sqrt_nonneg _))
  have hcont1 : ContinuousOn (ellipticCubicPrim1 a b c k) (Icc a x) :=
    (continuousOn_ellipticCubicPrim1 hba c hk_lt).mono Icc_subset_Ici_self
  have hint1 : IntervalIntegrable (fun z ↦ 1 / √((z - a) * (z - b) * (z - c))) volume a x :=
    intervalIntegrable_deriv_of_nonneg (by simpa [uIcc_of_le hax.le] using hcont1)
      (by
        simpa [min_eq_left hax.le, max_eq_right hax.le] using
          fun z (hz : z ∈ Ioo a x) ↦ hasDerivAt_ellipticCubicPrim1 hz.1 hba hcb hk)
      (fun z _ ↦ by positivity)
  have hsub_eq := integral_eq_sub_of_hasDerivAt_of_le hax.le hcont_sub hderiv_sub hint_sub
  have hf1_eq := intervalIntegral_inv_sqrt_cubic hax hba hcb hk
  have hsplit : (fun z ↦ z / √((z - a) * (z - b) * (z - c))) =
      fun z ↦ (z - a) / √((z - a) * (z - b) * (z - c)) +
        a * (1 / √((z - a) * (z - b) * (z - c))) := by
    funext z
    ring
  rw [hsplit, intervalIntegral.integral_add hint_sub (hint1.const_mul a),
    intervalIntegral.integral_const_mul, hsub_eq, hf1_eq]
  simp only [ellipticCubicPrim2Sub_self, sub_zero, ellipticCubicPrim2Sub_def]
  ring

/-- Explicit antiderivative for the single-pole incomplete cubic elliptic integral
`1 / ((z - p) * √((z - a) * (z - b) * (z - c)))` with `p < a` and `p ≠ b`. -/
def ellipticCubicPrimPole (a b c p k z : ℝ) : ℝ :=
  (2 / ((b - p) * √(a - c))) * legendreF (ellipticAmplitude z a b) k -
    (2 * (a - b) / ((a - p) * (b - p) * √(a - c))) *
      legendrePi (ellipticAmplitude z a b) k ((b - p) / (a - p))

/-- Unfolding lemma for `ellipticCubicPrimPole`. -/
theorem ellipticCubicPrimPole_def (a b c p k z : ℝ) :
    ellipticCubicPrimPole a b c p k z =
      (2 / ((b - p) * √(a - c))) * legendreF (ellipticAmplitude z a b) k -
        (2 * (a - b) / ((a - p) * (b - p) * √(a - c))) *
          legendrePi (ellipticAmplitude z a b) k ((b - p) / (a - p)) := (rfl)

/-- At `z = a`, `ellipticCubicPrimPole` vanishes. -/
@[simp]
theorem ellipticCubicPrimPole_self (a b c p k : ℝ) : ellipticCubicPrimPole a b c p k a = 0 := by
  simp [ellipticCubicPrimPole_def]

/-- `ellipticCubicPrimPole` is continuous on `[a, ∞)` when `k ^ 2 < 1`, `b < a`, and `p < a`. -/
theorem continuousOn_ellipticCubicPrimPole {a b : ℝ} (hba : b < a) (c : ℝ) {p : ℝ} (hpa : p < a)
    {k : ℝ} (hk : k ^ 2 < 1) :
    ContinuousOn (ellipticCubicPrimPole a b c p k) (Ici a) := by
  have hh_lt : (b - p) / (a - p) < 1 := by
    rw [div_lt_one (sub_pos.mpr hpa)]
    linarith
  unfold ellipticCubicPrimPole
  exact (continuousOn_const.mul ((continuous_legendreF hk).comp_continuousOn
    (continuousOn_ellipticAmplitude hba))).sub
    (continuousOn_const.mul ((continuous_legendrePi hk hh_lt).comp_continuousOn
      (continuousOn_ellipticAmplitude hba)))

private lemma pole_sqrt_cubic_deriv_eq {a b c p k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hpa : p < a) (hpb : p ≠ b) (hk : k ^ 2 = (b - c) / (a - c)) :
    (2 / ((b - p) * √(a - c))) *
        ((1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2) ^ (-1 / 2 : ℝ) *
          (√(a - b) / (2 * (z - b) * √(z - a)))) -
      (2 * (a - b) / ((a - p) * (b - p) * √(a - c))) *
        ((1 - ((b - p) / (a - p)) * sin (ellipticAmplitude z a b) ^ 2)⁻¹ *
          (1 - k ^ 2 * sin (ellipticAmplitude z a b) ^ 2) ^ (-1 / 2 : ℝ) *
          (√(a - b) / (2 * (z - b) * √(z - a)))) =
      1 / ((z - p) * √((z - a) * (z - b) * (z - c))) := by
  have hsin_h : 1 - ((b - p) / (a - p)) * sin (ellipticAmplitude z a b) ^ 2 =
      ((a - b) * (z - p)) / ((a - p) * (z - b)) := by
    rw [sin_sq_ellipticAmplitude haz.le hba]
    have hap : a - p ≠ 0 := by linarith
    have hzb : z - b ≠ 0 := by linarith
    field_simp
    ring
  rw [legendreF_integrand_eq_inv_sqrt, sqrt_one_sub_sq_mul_sin_sq haz hba hcb hk, hsin_h,
    inv_div, sqrt_cubic_mul haz hba]
  have hp1 : √(a - b) ≠ 0 ∧ √(a - c) ≠ 0 :=
    ⟨sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith)⟩
  have hp2 : √(z - a) ≠ 0 ∧ √(z - b) ≠ 0 ∧ √(z - c) ≠ 0 :=
    ⟨sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith), sqrt_ne_of_pos (by linarith)⟩
  have hlin : z - b ≠ 0 ∧ z - p ≠ 0 ∧ b - p ≠ 0 :=
    ⟨by linarith, by linarith, sub_ne_zero.mpr hpb.symm⟩
  field_simp [hp1.1, hp1.2, hp2.1, hp2.2.1, hp2.2.2, hlin.1, hlin.2.1, hlin.2.2]
  rw [sq_sqrt (by linarith : 0 ≤ z - b)]
  ring

/-- Derivative of `ellipticCubicPrimPole` on `(a, ∞)` when `p < a` and `p ≠ b`. -/
theorem hasDerivAt_ellipticCubicPrimPole {a b c p k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hpa : p < a) (hpb : p ≠ b) (hk : k ^ 2 = (b - c) / (a - c)) :
    HasDerivAt (ellipticCubicPrimPole a b c p k)
      (1 / ((z - p) * √((z - a) * (z - b) * (z - c)))) z := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hh_lt : (b - p) / (a - p) < 1 := by
    rw [div_lt_one (sub_pos.mpr hpa)]
    linarith
  have hamp := hasDerivAt_ellipticAmplitude haz hba
  have hF := ((hasDerivAt_legendreF hk_lt (ellipticAmplitude z a b)).comp z hamp).const_mul
    (2 / ((b - p) * √(a - c)))
  have hPi := ((hasDerivAt_legendrePi hk_lt hh_lt (ellipticAmplitude z a b)).comp z
    hamp).const_mul (2 * (a - b) / ((a - p) * (b - p) * √(a - c)))
  exact (hF.sub hPi).congr_deriv (pole_sqrt_cubic_deriv_eq haz hba hcb hpa hpb hk)

private lemma intervalIntegrable_inv_sub_mul_sqrt_cubic {a b c p k x : ℝ} (hax : a < x)
    (hba : b < a) (hcb : c < b) (hpa : p < a) (hpb : p ≠ b) (hk : k ^ 2 = (b - c) / (a - c)) :
    IntervalIntegrable (fun z ↦ 1 / ((z - p) * √((z - a) * (z - b) * (z - c)))) volume a x := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hcont : ContinuousOn (ellipticCubicPrimPole a b c p k) (Icc a x) :=
    (continuousOn_ellipticCubicPrimPole hba c hpa hk_lt).mono Icc_subset_Ici_self
  refine intervalIntegrable_deriv_of_nonneg (by simpa [uIcc_of_le hax.le] using hcont)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [min_eq_left hax.le, max_eq_right hax.le] at hz
    exact hasDerivAt_ellipticCubicPrimPole hz.1 hba hcb hpa hpb hk
  · rw [min_eq_left hax.le, max_eq_right hax.le] at hz
    exact div_nonneg zero_le_one (mul_nonneg (by linarith [hz.1]) (sqrt_nonneg _))

/-- **Single-pole incomplete cubic integral**:
for `x > a > b > c`, `p < a`, `p ≠ b`, and `k ^ 2 = (b - c) / (a - c)`,
`∫ z in a..x, 1 / ((z - p) * √((z - a) * (z - b) * (z - c)))` equals
`(2 / ((b - p) * √(a - c))) * legendreF α k -
(2 * (a - b) / ((a - p) * (b - p) * √(a - c))) * legendrePi α k ((b - p) / (a - p))`
where `α = ellipticAmplitude x a b`. -/
theorem intervalIntegral_inv_sub_mul_sqrt_cubic {a b c p k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hpa : p < a) (hpb : p ≠ b) (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / ((z - p) * √((z - a) * (z - b) * (z - c))) =
      (2 / ((b - p) * √(a - c))) * legendreF (ellipticAmplitude x a b) k -
        (2 * (a - b) / ((a - p) * (b - p) * √(a - c))) *
          legendrePi (ellipticAmplitude x a b) k ((b - p) / (a - p)) := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (hcb.trans hba))]
    linarith
  have hderiv : ∀ z ∈ Ioo a x,
      HasDerivAt (ellipticCubicPrimPole a b c p k)
        (1 / ((z - p) * √((z - a) * (z - b) * (z - c)))) z :=
    fun z hz ↦ hasDerivAt_ellipticCubicPrimPole hz.1 hba hcb hpa hpb hk
  have hcont : ContinuousOn (ellipticCubicPrimPole a b c p k) (Icc a x) :=
    (continuousOn_ellipticCubicPrimPole hba c hpa hk_lt).mono Icc_subset_Ici_self
  have hint := intervalIntegrable_inv_sub_mul_sqrt_cubic hax hba hcb hpa hpb hk
  have heq := integral_eq_sub_of_hasDerivAt_of_le hax.le hcont hderiv hint
  simpa [ellipticCubicPrimPole_def] using heq

/-- Explicit antiderivative for `1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c)))`. -/
def ellipticCubicPrimQuad (a b c d k z : ℝ) : ℝ :=
  2 * legendreF (ellipticAmplitude z a b) k / ((b ^ 2 - d ^ 2) * √(a - c)) -
    (a - b) * legendrePi (ellipticAmplitude z a b) k ((b - d) / (a - d)) /
      (d * (b - d) * (a - d) * √(a - c)) +
    (a - b) * legendrePi (ellipticAmplitude z a b) k ((b + d) / (a + d)) /
      (d * (b + d) * (a + d) * √(a - c))

/-- Unfolding lemma for `ellipticCubicPrimQuad`. -/
theorem ellipticCubicPrimQuad_def (a b c d k z : ℝ) :
    ellipticCubicPrimQuad a b c d k z =
      2 * legendreF (ellipticAmplitude z a b) k / ((b ^ 2 - d ^ 2) * √(a - c)) -
        (a - b) * legendrePi (ellipticAmplitude z a b) k ((b - d) / (a - d)) /
          (d * (b - d) * (a - d) * √(a - c)) +
        (a - b) * legendrePi (ellipticAmplitude z a b) k ((b + d) / (a + d)) /
          (d * (b + d) * (a + d) * √(a - c)) := (rfl)

/-- At `z = a`, `ellipticCubicPrimQuad` vanishes. -/
@[simp]
theorem ellipticCubicPrimQuad_self (a b c d k : ℝ) : ellipticCubicPrimQuad a b c d k a = 0 := by
  simp [ellipticCubicPrimQuad_def]

/-- Linear combination relation expressing `ellipticCubicPrimQuad` via `ellipticCubicPrimPole`. -/
theorem ellipticCubicPrimQuad_eq_sub_pole {a b c d : ℝ} (hd : d ≠ 0) (hda : d ≠ a)
    (hdna : d ≠ -a) (hdb : d ≠ b) (hdnb : d ≠ -b) (hac : c < a) (k z : ℝ) :
    ellipticCubicPrimQuad a b c d k z =
      (1 / (2 * d)) *
        (ellipticCubicPrimPole a b c d k z - ellipticCubicPrimPole a b c (-d) k z) := by
  have had1 : a - d ≠ 0 := sub_ne_zero.mpr hda.symm
  have had2 : a + d ≠ 0 := by intro h; exact hdna (by linarith)
  have hbd1 : b - d ≠ 0 := sub_ne_zero.mpr hdb.symm
  have hbd2 : b + d ≠ 0 := by intro h; exact hdnb (by linarith)
  have hbd_sq : b ^ 2 - d ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hbd2 hbd1
  have hsac : √(a - c) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr hac)).ne'
  simp only [ellipticCubicPrimQuad_def, ellipticCubicPrimPole_def, sub_neg_eq_add]
  field_simp
  ring

/-- `ellipticCubicPrimQuad` is continuous on `[a, ∞)` when `k ^ 2 < 1`, `b < a`, `d ≠ 0`,
`-a < d < a`, `d ≠ b`, and `d ≠ -b`. -/
theorem continuousOn_ellipticCubicPrimQuad {a b c d : ℝ} (hba : b < a) (hca : c < a)
    (hd : d ≠ 0) (hna : -a < d) (hda : d < a) (hdb : d ≠ b) (hdnb : d ≠ -b) {k : ℝ}
    (hk : k ^ 2 < 1) :
    ContinuousOn (ellipticCubicPrimQuad a b c d k) (Ici a) := by
  have h1 := continuousOn_ellipticCubicPrimPole hba c hda hk
  have h2 := continuousOn_ellipticCubicPrimPole hba c (p := -d) (by linarith) hk
  refine ((continuousOn_const (c := 1 / (2 * d))).mul (h1.sub h2)).congr fun z _ ↦ ?_
  exact ellipticCubicPrimQuad_eq_sub_pole hd hda.ne (by linarith) hdb hdnb hca k z

private lemma inv_sq_sub_mul_eq {z d : ℝ} (S : ℝ) (hd : d ≠ 0) (hzd : z ≠ d) (hznd : z ≠ -d) :
    1 / ((z ^ 2 - d ^ 2) * S) = (1 / (2 * d)) * (1 / ((z - d) * S) - 1 / ((z - -d) * S)) := by
  have h1 : z - d ≠ 0 := sub_ne_zero.mpr hzd
  have h2 : z + d ≠ 0 := by intro h; exact hznd (by linarith)
  have hsq : z ^ 2 - d ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h2 h1
  rw [sub_neg_eq_add]
  field_simp
  ring

/-- Derivative of `ellipticCubicPrimQuad` on `(a, ∞)`. -/
theorem hasDerivAt_ellipticCubicPrimQuad {a b c d k z : ℝ} (haz : a < z) (hba : b < a)
    (hcb : c < b) (hd : d ≠ 0) (hna : -a < d) (hda : d < a) (hdb : d ≠ b) (hdnb : d ≠ -b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    HasDerivAt (ellipticCubicPrimQuad a b c d k)
      (1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c)))) z := by
  have h1 := hasDerivAt_ellipticCubicPrimPole haz hba hcb hda hdb hk
  have h2 := hasDerivAt_ellipticCubicPrimPole haz hba hcb (p := -d) (by linarith)
    (by intro h; exact hdnb (by linarith)) hk
  have hcongr : ellipticCubicPrimQuad a b c d k =ᶠ[𝓝 z]
      fun w ↦ (1 / (2 * d)) *
        (ellipticCubicPrimPole a b c d k w - ellipticCubicPrimPole a b c (-d) k w) :=
    Eventually.of_forall fun w ↦
      ellipticCubicPrimQuad_eq_sub_pole hd hda.ne (by linarith) hdb hdnb (hcb.trans hba) k w
  refine (((h1.sub h2).const_mul (1 / (2 * d))).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [inv_sq_sub_mul_eq _ hd (by linarith) (by linarith)]

/-- **Quadratic denominator incomplete cubic integral**:
for `x > a > b > c` and `d ≠ 0`, `-a < d < a`, `d ≠ b`, `d ≠ -b`, with
`k ^ 2 = (b - c) / (a - c)`, `α = ellipticAmplitude x a b`, `h₁ = (b - d) / (a - d)`, and
`h₂ = (b + d) / (a + d)`, `∫ z in a..x, 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c)))`
equals `2 * legendreF α k / ((b ^ 2 - d ^ 2) * √(a - c)) - (a - b) * legendrePi α k h₁ /
(d * (b - d) * (a - d) * √(a - c)) + (a - b) * legendrePi α k h₂ /
(d * (b + d) * (a + d) * √(a - c))`. -/
theorem intervalIntegral_inv_sq_sub_mul_sqrt_cubic {a b c d k x : ℝ} (hax : a < x) (hba : b < a)
    (hcb : c < b) (hd : d ≠ 0) (hna : -a < d) (hda : d < a) (hdb : d ≠ b) (hdnb : d ≠ -b)
    (hk : k ^ 2 = (b - c) / (a - c)) :
    ∫ z in a..x, 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c))) =
      2 * legendreF (ellipticAmplitude x a b) k / ((b ^ 2 - d ^ 2) * √(a - c)) -
        (a - b) * legendrePi (ellipticAmplitude x a b) k ((b - d) / (a - d)) /
          (d * (b - d) * (a - d) * √(a - c)) +
        (a - b) * legendrePi (ellipticAmplitude x a b) k ((b + d) / (a + d)) /
          (d * (b + d) * (a + d) * √(a - c)) := by
  have hnb : -d ≠ b := fun h ↦ hdnb (by linarith)
  have hint1 := intervalIntegrable_inv_sub_mul_sqrt_cubic hax hba hcb hda hdb hk
  have hint2 := intervalIntegrable_inv_sub_mul_sqrt_cubic hax hba hcb (p := -d)
    (by linarith) hnb hk
  have hcongr : EqOn
      (fun z ↦ 1 / ((z ^ 2 - d ^ 2) * √((z - a) * (z - b) * (z - c))))
      (fun z ↦ (1 / (2 * d)) *
        (1 / ((z - d) * √((z - a) * (z - b) * (z - c))) -
          1 / ((z - -d) * √((z - a) * (z - b) * (z - c)))))
      (uIcc a x) := by
    intro z hz
    rw [uIcc_of_le hax.le] at hz
    exact inv_sq_sub_mul_eq _ hd (by linarith [hz.1]) (by linarith [hz.1])
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral_inv_sub_mul_sqrt_cubic hax hba hcb hda hdb hk,
    intervalIntegral_inv_sub_mul_sqrt_cubic hax hba hcb (p := -d) (by linarith) hnb hk]
  calc
    (1 / (2 * d)) * (ellipticCubicPrimPole a b c d k x -
        ellipticCubicPrimPole a b c (-d) k x)
      = ellipticCubicPrimQuad a b c d k x :=
        (ellipticCubicPrimQuad_eq_sub_pole hd hda.ne (by linarith) hdb hdnb
          (hcb.trans hba) k x).symm
    _ = _ := ellipticCubicPrimQuad_def a b c d k x

/-- Explicit antiderivative for
`z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))`. -/
def ellipticCubicPrimSqBilinear (a₁ a₂ a₃ a₄ a₅ k z : ℝ) : ℝ :=
  2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) *
      legendreF (ellipticAmplitude z a₁ a₂) k -
    2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) *
      legendrePi (ellipticAmplitude z a₁ a₂) k ((a₂ - a₄) / (a₁ - a₄)) +
    2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) *
      legendrePi (ellipticAmplitude z a₁ a₂) k ((a₂ - a₅) / (a₁ - a₅))

/-- Unfolding lemma for `ellipticCubicPrimSqBilinear`. -/
theorem ellipticCubicPrimSqBilinear_def (a₁ a₂ a₃ a₄ a₅ k z : ℝ) :
    ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k z =
      2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) *
          legendreF (ellipticAmplitude z a₁ a₂) k -
        2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) *
          legendrePi (ellipticAmplitude z a₁ a₂) k ((a₂ - a₄) / (a₁ - a₄)) +
        2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) *
          legendrePi (ellipticAmplitude z a₁ a₂) k ((a₂ - a₅) / (a₁ - a₅)) := (rfl)

/-- At `z = a₁`, `ellipticCubicPrimSqBilinear` vanishes. -/
@[simp]
theorem ellipticCubicPrimSqBilinear_self (a₁ a₂ a₃ a₄ a₅ k : ℝ) :
    ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k a₁ = 0 := by
  simp [ellipticCubicPrimSqBilinear_def]

/-- Linear combination expressing `ellipticCubicPrimSqBilinear` via `ellipticCubicPrim1` and
`ellipticCubicPrimPole`. -/
theorem ellipticCubicPrimSqBilinear_eq {a₁ a₂ a₃ a₄ a₅ : ℝ} (ha₄₁ : a₄ < a₁)
    (ha₅₄ : a₅ < a₄) (ha₄₂ : a₄ ≠ a₂) (ha₅₂ : a₅ ≠ a₂) (ha₁₃ : a₃ < a₁) (k z : ℝ) :
    ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k z =
      ellipticCubicPrim1 a₁ a₂ a₃ k z +
        (a₄ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₄ k z -
        (a₅ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₅ k z := by
  have h1 : a₄ - a₅ ≠ 0 := sub_ne_zero.mpr ha₅₄.ne'
  have h2 : a₂ - a₄ ≠ 0 := sub_ne_zero.mpr ha₄₂.symm
  have h3 : a₂ - a₅ ≠ 0 := sub_ne_zero.mpr ha₅₂.symm
  have h4 : a₁ - a₄ ≠ 0 := sub_ne_zero.mpr ha₄₁.ne'
  have h5 : a₁ - a₅ ≠ 0 := sub_ne_zero.mpr (ha₅₄.trans ha₄₁).ne'
  have hs : √(a₁ - a₃) ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr ha₁₃)).ne'
  simp only [ellipticCubicPrimSqBilinear_def, ellipticCubicPrim1_def, ellipticCubicPrimPole_def]
  field_simp
  ring

/-- `ellipticCubicPrimSqBilinear` is continuous on `[a₁, ∞)` when `k ^ 2 < 1`, `a₂ < a₁`,
`a₃ < a₁`, `a₁ > a₄ > a₅`, `a₄ ≠ a₂`, and `a₅ ≠ a₂`. -/
theorem continuousOn_ellipticCubicPrimSqBilinear {a₁ a₂ a₃ a₄ a₅ : ℝ} (ha₂₁ : a₂ < a₁)
    (ha₁₃ : a₃ < a₁) (ha₄₁ : a₄ < a₁) (ha₅₄ : a₅ < a₄) (ha₄₂ : a₄ ≠ a₂) (ha₅₂ : a₅ ≠ a₂)
    {k : ℝ} (hk : k ^ 2 < 1) :
    ContinuousOn (ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k) (Ici a₁) := by
  have h0 := continuousOn_ellipticCubicPrim1 ha₂₁ a₃ hk
  have h1 := (continuousOn_const (c := a₄ ^ 2 / (a₄ - a₅))).mul
    (continuousOn_ellipticCubicPrimPole ha₂₁ a₃ ha₄₁ hk)
  have h2 := (continuousOn_const (c := a₅ ^ 2 / (a₄ - a₅))).mul
    (continuousOn_ellipticCubicPrimPole ha₂₁ a₃ (ha₅₄.trans ha₄₁) hk)
  refine ((h0.add h1).sub h2).congr fun z _ ↦ ?_
  exact ellipticCubicPrimSqBilinear_eq ha₄₁ ha₅₄ ha₄₂ ha₅₂ ha₁₃ k z

private lemma sq_div_linear_mul_eq {z a₄ a₅ : ℝ} (S : ℝ) (h45 : a₄ ≠ a₅) (hz4 : z ≠ a₄)
    (hz5 : z ≠ a₅) :
    z ^ 2 / ((z - a₄) * (z - a₅) * S) =
      1 / S + (a₄ ^ 2 / (a₄ - a₅)) * (1 / ((z - a₄) * S)) -
        (a₅ ^ 2 / (a₄ - a₅)) * (1 / ((z - a₅) * S)) := by
  have h1 : a₄ - a₅ ≠ 0 := sub_ne_zero.mpr h45
  have h2 : z - a₄ ≠ 0 := sub_ne_zero.mpr hz4
  have h3 : z - a₅ ≠ 0 := sub_ne_zero.mpr hz5
  field_simp
  ring

/-- Derivative of `ellipticCubicPrimSqBilinear` on `(a₁, ∞)`. -/
theorem hasDerivAt_ellipticCubicPrimSqBilinear {a₁ a₂ a₃ a₄ a₅ k z : ℝ} (haz : a₁ < z)
    (ha₂₁ : a₂ < a₁) (ha₃₂ : a₃ < a₂) (ha₄₁ : a₄ < a₁) (ha₅₄ : a₅ < a₄)
    (ha₄₂ : a₄ ≠ a₂) (ha₅₂ : a₅ ≠ a₂) (hk : k ^ 2 = (a₂ - a₃) / (a₁ - a₃)) :
    HasDerivAt (ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k)
      (z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))) z := by
  have h0 := hasDerivAt_ellipticCubicPrim1 haz ha₂₁ ha₃₂ hk
  have h1 := (hasDerivAt_ellipticCubicPrimPole haz ha₂₁ ha₃₂ ha₄₁ ha₄₂ hk).const_mul
    (a₄ ^ 2 / (a₄ - a₅))
  have h2 := (hasDerivAt_ellipticCubicPrimPole haz ha₂₁ ha₃₂ (ha₅₄.trans ha₄₁) ha₅₂ hk).const_mul
    (a₅ ^ 2 / (a₄ - a₅))
  have hcongr : ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k =ᶠ[𝓝 z]
      fun w ↦ ellipticCubicPrim1 a₁ a₂ a₃ k w +
        (a₄ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₄ k w -
        (a₅ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₅ k w :=
    Eventually.of_forall fun w ↦
      ellipticCubicPrimSqBilinear_eq ha₄₁ ha₅₄ ha₄₂ ha₅₂ (ha₃₂.trans ha₂₁) k w
  refine (((h0.add h1).sub h2).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [sq_div_linear_mul_eq _ ha₅₄.ne' (by linarith) (by linarith)]

/-- **Quadratic numerator and bilinear denominator cubic integral**:
for `x > a₁ > a₂ > a₃` and `a₁ > a₄ > a₅`, `a₄ ≠ a₂`, `a₅ ≠ a₂`, with
`k ^ 2 = (a₂ - a₃) / (a₁ - a₃)`, `α = ellipticAmplitude x a₁ a₂`, `h₁ = (a₂ - a₄) / (a₁ - a₄)`,
and `h₂ = (a₂ - a₅) / (a₁ - a₅)`, the integral
`∫ z in a₁..x, z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))` equals
`2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) * legendreF α k -
2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) * legendrePi α k h₁ +
2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) * legendrePi α k h₂`. -/
theorem intervalIntegral_sq_div_linear_mul_sqrt_cubic {a₁ a₂ a₃ a₄ a₅ k x : ℝ}
    (hax : a₁ < x) (ha₂₁ : a₂ < a₁) (ha₃₂ : a₃ < a₂) (ha₄₁ : a₄ < a₁) (ha₅₄ : a₅ < a₄)
    (ha₄₂ : a₄ ≠ a₂) (ha₅₂ : a₅ ≠ a₂) (hk : k ^ 2 = (a₂ - a₃) / (a₁ - a₃)) :
    ∫ z in a₁..x, z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃))) =
      2 * a₂ ^ 2 / ((a₂ - a₄) * (a₂ - a₅) * √(a₁ - a₃)) *
          legendreF (ellipticAmplitude x a₁ a₂) k -
        2 * a₄ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₄) * (a₂ - a₄) * √(a₁ - a₃)) *
          legendrePi (ellipticAmplitude x a₁ a₂) k ((a₂ - a₄) / (a₁ - a₄)) +
        2 * a₅ ^ 2 * (a₁ - a₂) / ((a₄ - a₅) * (a₁ - a₅) * (a₂ - a₅) * √(a₁ - a₃)) *
          legendrePi (ellipticAmplitude x a₁ a₂) k ((a₂ - a₅) / (a₁ - a₅)) := by
  have hk_lt : k ^ 2 < 1 := by
    rw [hk, div_lt_one (sub_pos.mpr (ha₃₂.trans ha₂₁))]
    linarith
  have ha₅₁ : a₅ < a₁ := ha₅₄.trans ha₄₁
  have hcont0 : ContinuousOn (ellipticCubicPrim1 a₁ a₂ a₃ k) (Icc a₁ x) :=
    (continuousOn_ellipticCubicPrim1 ha₂₁ a₃ hk_lt).mono Icc_subset_Ici_self
  have hint0 : IntervalIntegrable
      (fun z ↦ 1 / √((z - a₁) * (z - a₂) * (z - a₃))) volume a₁ x :=
    intervalIntegrable_deriv_of_nonneg (by simpa [uIcc_of_le hax.le] using hcont0)
      (by
        simpa [min_eq_left hax.le, max_eq_right hax.le] using
          fun z (hz : z ∈ Ioo a₁ x) ↦ hasDerivAt_ellipticCubicPrim1 hz.1 ha₂₁ ha₃₂ hk)
      (fun z _ ↦ by positivity)
  have hint1 := intervalIntegrable_inv_sub_mul_sqrt_cubic hax ha₂₁ ha₃₂ ha₄₁ ha₄₂ hk
  have hint2 := intervalIntegrable_inv_sub_mul_sqrt_cubic hax ha₂₁ ha₃₂ ha₅₁ ha₅₂ hk
  have hcongr : EqOn
      (fun z ↦ z ^ 2 / ((z - a₄) * (z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃))))
      (fun z ↦ 1 / √((z - a₁) * (z - a₂) * (z - a₃)) +
        (a₄ ^ 2 / (a₄ - a₅)) *
          (1 / ((z - a₄) * √((z - a₁) * (z - a₂) * (z - a₃)))) -
        (a₅ ^ 2 / (a₄ - a₅)) *
          (1 / ((z - a₅) * √((z - a₁) * (z - a₂) * (z - a₃)))))
      (uIcc a₁ x) := by
    intro z hz
    rw [uIcc_of_le hax.le] at hz
    exact sq_div_linear_mul_eq _ ha₅₄.ne' (by linarith [hz.1]) (by linarith [hz.1])
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hint0.add (hint1.const_mul _)) (hint2.const_mul _),
    intervalIntegral.integral_add hint0 (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sqrt_cubic hax ha₂₁ ha₃₂ hk,
    intervalIntegral_inv_sub_mul_sqrt_cubic hax ha₂₁ ha₃₂ ha₄₁ ha₄₂ hk,
    intervalIntegral_inv_sub_mul_sqrt_cubic hax ha₂₁ ha₃₂ ha₅₁ ha₅₂ hk]
  calc
    ellipticCubicPrim1 a₁ a₂ a₃ k x +
        (a₄ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₄ k x -
        (a₅ ^ 2 / (a₄ - a₅)) * ellipticCubicPrimPole a₁ a₂ a₃ a₅ k x
      = ellipticCubicPrimSqBilinear a₁ a₂ a₃ a₄ a₅ k x :=
        (ellipticCubicPrimSqBilinear_eq ha₄₁ ha₅₄ ha₄₂ ha₅₂ (ha₃₂.trans ha₂₁) k x).symm
    _ = _ := ellipticCubicPrimSqBilinear_def a₁ a₂ a₃ a₄ a₅ k x

end Real
