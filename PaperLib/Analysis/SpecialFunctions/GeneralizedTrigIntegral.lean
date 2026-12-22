module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExt
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Mehler

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Böhmer's Generalized Sine and Cosine Integrals and Auxiliary Functions

This module develops Böhmer's generalized sine and cosine integrals (`Complex.genSinIntegral`,
`Complex.genCosIntegral`) and their non-oscillatory auxiliary functions (`Complex.genTrigAuxF`,
`Complex.genTrigAuxG`) on the logarithmic Riemann surface (`*Sheet`) and principal branch `ℂ`,
built directly from `Complex.upperGammaSheet` and `Complex.upperIncompleteGamma`.

## Main declarations

* `Complex.genSinIntegralSheet`, `Complex.genCosIntegralSheet`, `Complex.genTrigAuxFSheet`,
  `Complex.genTrigAuxGSheet`, `Complex.genSinIntegral`, `Complex.genCosIntegral`,
  `Complex.genTrigAuxF`, `Complex.genTrigAuxG`: definitions, trig identities, conjugation,
  `a = 1` evaluations, `a + 1` recurrences, derivatives, entirety/holomorphy, and monodromy.
* `Complex.genTrigAuxFSheet_eq_stieltjes_integral`,
  `Complex.genTrigAuxGSheet_eq_stieltjes_integral`, `Complex.genTrigAuxF_pos`,
  `Complex.genTrigAuxG_pos`, `Complex.tendsto_integral_cpow_mul_sin_eq_genSinIntegral`,
  `Complex.tendsto_integral_cpow_mul_cos_eq_genCosIntegral`: Stieltjes and oscillatory integrals.
* `Complex.genSinIntegral_zero_left_ofReal`, `Complex.genCosIntegral_zero_left_ofReal`,
  `Complex.fresnelS_eq_genSinIntegral`, `Complex.fresnelC_eq_genCosIntegral`,
  `Complex.half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf`,
  `Complex.half_sub_genSinIntegralSheet_half_eq_erf`,
  `Complex.half_sub_genCosIntegralSheet_half_eq_erf`: classical special-function bridges.

## References

* Gergő Nemes, *Asymptotic expansions for the generalised trigonometric integral and its zeros*,
  arXiv:2412.19174 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology Interval Real

namespace Complex

/-! ### Logarithmic-sheet and principal-branch definitions -/

/-- Böhmer's generalized sine integral on the logarithmic sheet. -/
def genSinIntegralSheet (a w : ℂ) : ℂ := (1 / (2 * Complex.I)) *
  (Complex.exp (Real.pi / 2 * Complex.I * a) *
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) -
    Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
      Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I))

/-- Unfolding lemma for `Complex.genSinIntegralSheet`. -/
theorem genSinIntegralSheet_def (a w : ℂ) : genSinIntegralSheet a w = (1 / (2 * Complex.I)) *
    (Complex.exp (Real.pi / 2 * Complex.I * a) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) -
      Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I)) := by rfl

/-- Böhmer's generalized cosine integral on the logarithmic sheet. -/
def genCosIntegralSheet (a w : ℂ) : ℂ := (1 / 2) *
  (Complex.exp (Real.pi / 2 * Complex.I * a) *
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) +
    Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
      Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I))

/-- Unfolding lemma for `Complex.genCosIntegralSheet`. -/
theorem genCosIntegralSheet_def (a w : ℂ) : genCosIntegralSheet a w = (1 / 2) *
    (Complex.exp (Real.pi / 2 * Complex.I * a) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) +
      Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I)) := by rfl

/-- Non-oscillatory auxiliary function `f(a, e^w)` on the logarithmic sheet. -/
def genTrigAuxFSheet (a w : ℂ) : ℂ := (1 / (2 * Complex.I)) *
  (Complex.exp (Real.pi / 2 * Complex.I * a - Complex.exp w * Complex.I) *
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) -
    Complex.exp (-(Real.pi / 2 * Complex.I * a) + Complex.exp w * Complex.I) *
      Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I))

/-- Unfolding lemma for `Complex.genTrigAuxFSheet`. -/
theorem genTrigAuxFSheet_def (a w : ℂ) : genTrigAuxFSheet a w = (1 / (2 * Complex.I)) *
    (Complex.exp (Real.pi / 2 * Complex.I * a - Complex.exp w * Complex.I) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) -
      Complex.exp (-(Real.pi / 2 * Complex.I * a) + Complex.exp w * Complex.I) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I)) := by rfl

/-- Non-oscillatory auxiliary function `g(a, e^w)` on the logarithmic sheet. -/
def genTrigAuxGSheet (a w : ℂ) : ℂ := (1 / 2) *
  (Complex.exp (Real.pi / 2 * Complex.I * a - Complex.exp w * Complex.I) *
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) +
    Complex.exp (-(Real.pi / 2 * Complex.I * a) + Complex.exp w * Complex.I) *
      Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I))

/-- Unfolding lemma for `Complex.genTrigAuxGSheet`. -/
theorem genTrigAuxGSheet_def (a w : ℂ) : genTrigAuxGSheet a w = (1 / 2) *
    (Complex.exp (Real.pi / 2 * Complex.I * a - Complex.exp w * Complex.I) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) +
      Complex.exp (-(Real.pi / 2 * Complex.I * a) + Complex.exp w * Complex.I) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I)) := by rfl

/-- Principal branch of Böhmer's generalized sine integral on `ℂ`. -/
def genSinIntegral (a z : ℂ) : ℂ :=
  if z = 0 then (if 0 < a.re then Complex.Gamma a * Complex.sin (Real.pi / 2 * a) else 0)
  else genSinIntegralSheet a (Complex.log z)

/-- Unfolding lemma for `Complex.genSinIntegral`. -/
theorem genSinIntegral_def (a z : ℂ) : genSinIntegral a z =
    if z = 0 then (if 0 < a.re then Complex.Gamma a * Complex.sin (Real.pi / 2 * a) else 0)
    else genSinIntegralSheet a (Complex.log z) := by rfl

/-- Principal branch of Böhmer's generalized cosine integral on `ℂ`. -/
def genCosIntegral (a z : ℂ) : ℂ :=
  if z = 0 then (if 0 < a.re then Complex.Gamma a * Complex.cos (Real.pi / 2 * a) else 0)
  else genCosIntegralSheet a (Complex.log z)

/-- Unfolding lemma for `Complex.genCosIntegral`. -/
theorem genCosIntegral_def (a z : ℂ) : genCosIntegral a z =
    if z = 0 then (if 0 < a.re then Complex.Gamma a * Complex.cos (Real.pi / 2 * a) else 0)
    else genCosIntegralSheet a (Complex.log z) := by rfl

/-- Principal branch of the generalized trigonometric auxiliary function `f(a, z)` on `ℂ`. -/
def genTrigAuxF (a z : ℂ) : ℂ := if z = 0 then 0 else genTrigAuxFSheet a (Complex.log z)

/-- Unfolding lemma for `Complex.genTrigAuxF`. -/
theorem genTrigAuxF_def (a z : ℂ) :
    genTrigAuxF a z = if z = 0 then 0 else genTrigAuxFSheet a (Complex.log z) := by rfl

/-- Principal branch of the generalized trigonometric auxiliary function `g(a, z)` on `ℂ`. -/
def genTrigAuxG (a z : ℂ) : ℂ := if z = 0 then 0 else genTrigAuxGSheet a (Complex.log z)

/-- Unfolding lemma for `Complex.genTrigAuxG`. -/
theorem genTrigAuxG_def (a z : ℂ) :
    genTrigAuxG a z = if z = 0 then 0 else genTrigAuxGSheet a (Complex.log z) := by rfl

/-- Value of `genSinIntegral a 0`. -/
@[simp] theorem genSinIntegral_zero_right (a : ℂ) : genSinIntegral a 0 =
    if 0 < a.re then Complex.Gamma a * Complex.sin (Real.pi / 2 * a) else 0 := by
  simp [genSinIntegral_def]

/-- Value of `genCosIntegral a 0`. -/
@[simp] theorem genCosIntegral_zero_right (a : ℂ) : genCosIntegral a 0 =
    if 0 < a.re then Complex.Gamma a * Complex.cos (Real.pi / 2 * a) else 0 := by
  simp [genCosIntegral_def]

/-- At `z = 0`, `genTrigAuxF a 0 = 0`. -/
@[simp] theorem genTrigAuxF_zero_right (a : ℂ) : genTrigAuxF a 0 = 0 := by simp [genTrigAuxF_def]

/-- At `z = 0`, `genTrigAuxG a 0 = 0`. -/
@[simp] theorem genTrigAuxG_zero_right (a : ℂ) : genTrigAuxG a 0 = 0 := by simp [genTrigAuxG_def]

/-- Off `z = 0`, `genSinIntegral a z = genSinIntegralSheet a (Complex.log z)`. -/
theorem genSinIntegral_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genSinIntegral a z = genSinIntegralSheet a (Complex.log z) := by simp [genSinIntegral_def, hz]

/-- Off `z = 0`, `genCosIntegral a z = genCosIntegralSheet a (Complex.log z)`. -/
theorem genCosIntegral_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genCosIntegral a z = genCosIntegralSheet a (Complex.log z) := by simp [genCosIntegral_def, hz]

/-- Off `z = 0`, `genTrigAuxF a z = genTrigAuxFSheet a (Complex.log z)`. -/
theorem genTrigAuxF_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genTrigAuxF a z = genTrigAuxFSheet a (Complex.log z) := by simp [genTrigAuxF_def, hz]

/-- Off `z = 0`, `genTrigAuxG a z = genTrigAuxGSheet a (Complex.log z)`. -/
theorem genTrigAuxG_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genTrigAuxG a z = genTrigAuxGSheet a (Complex.log z) := by simp [genTrigAuxG_def, hz]

private lemma upperIncompleteGamma_mul_exp_pi_div_two_aux (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Complex.upperIncompleteGamma a (z * exp (-(Real.pi / 2 * I))) =
        upperGammaSheet a (log z - Real.pi / 2 * I) ∧
      Complex.upperIncompleteGamma a (z * exp (Real.pi / 2 * I)) =
        upperGammaSheet a (log z + Real.pi / 2 * I) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne re hz.ne'
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have him : ((Real.pi / 2 : ℂ) * I).im = Real.pi / 2 := by simp
  refine ⟨?_, ?_⟩
  · rw [show z * exp (-(Real.pi / 2 * I)) = exp (log z - Real.pi / 2 * I) by
        rw [sub_eq_add_neg, exp_add, exp_log hz0],
      ← upperGammaSheet_eq_upperIncompleteGamma_exp a
        (abs_lt.2 ⟨by rw [sub_im, log_im, him]; linarith, by rw [sub_im, log_im, him]; linarith⟩)]
  · rw [show z * exp (Real.pi / 2 * I) = exp (log z + Real.pi / 2 * I) by rw [exp_add, exp_log hz0],
      ← upperGammaSheet_eq_upperIncompleteGamma_exp a
        (abs_lt.2 ⟨by rw [add_im, log_im, him]; linarith, by rw [add_im, log_im, him]; linarith⟩)]

/-- Principal-branch formula for `genSinIntegral` on `{z : 0 < z.re}`. -/
theorem genSinIntegral_of_re_pos (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genSinIntegral a z = (1 / (2 * Complex.I)) * (Complex.exp (Real.pi / 2 * Complex.I * a) *
      Complex.upperIncompleteGamma a (z * Complex.exp (-(Real.pi / 2 * Complex.I))) -
      Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
        Complex.upperIncompleteGamma a (z * Complex.exp (Real.pi / 2 * Complex.I))) := by
  have h := upperIncompleteGamma_mul_exp_pi_div_two_aux a hz
  rw [genSinIntegral_of_ne_zero a (ne_of_apply_ne re hz.ne'), genSinIntegralSheet_def, h.1, h.2]

/-- Principal-branch formula for `genCosIntegral` on `{z : 0 < z.re}`. -/
theorem genCosIntegral_of_re_pos (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genCosIntegral a z = (1 / 2) * (Complex.exp (Real.pi / 2 * Complex.I * a) *
      Complex.upperIncompleteGamma a (z * Complex.exp (-(Real.pi / 2 * Complex.I))) +
      Complex.exp (-(Real.pi / 2 * Complex.I * a)) *
        Complex.upperIncompleteGamma a (z * Complex.exp (Real.pi / 2 * Complex.I))) := by
  have h := upperIncompleteGamma_mul_exp_pi_div_two_aux a hz
  rw [genCosIntegral_of_ne_zero a (ne_of_apply_ne re hz.ne'), genCosIntegralSheet_def, h.1, h.2]

/-- Principal-branch formula for `genTrigAuxF` on `{z : 0 < z.re}`. -/
theorem genTrigAuxF_of_re_pos (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genTrigAuxF a z = (1 / (2 * Complex.I)) *
      (Complex.exp (Real.pi / 2 * Complex.I * a - z * Complex.I) *
        Complex.upperIncompleteGamma a (z * Complex.exp (-(Real.pi / 2 * Complex.I))) -
      Complex.exp (-(Real.pi / 2 * Complex.I * a) + z * Complex.I) *
        Complex.upperIncompleteGamma a (z * Complex.exp (Real.pi / 2 * Complex.I))) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne re hz.ne'
  have h := upperIncompleteGamma_mul_exp_pi_div_two_aux a hz
  rw [genTrigAuxF_of_ne_zero a hz0, genTrigAuxFSheet_def, exp_log hz0, h.1, h.2]

/-- Principal-branch formula for `genTrigAuxG` on `{z : 0 < z.re}`. -/
theorem genTrigAuxG_of_re_pos (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genTrigAuxG a z = (1 / 2) *
      (Complex.exp (Real.pi / 2 * Complex.I * a - z * Complex.I) *
        Complex.upperIncompleteGamma a (z * Complex.exp (-(Real.pi / 2 * Complex.I))) +
      Complex.exp (-(Real.pi / 2 * Complex.I * a) + z * Complex.I) *
        Complex.upperIncompleteGamma a (z * Complex.exp (Real.pi / 2 * Complex.I))) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne re hz.ne'
  have h := upperIncompleteGamma_mul_exp_pi_div_two_aux a hz
  rw [genTrigAuxG_of_ne_zero a hz0, genTrigAuxGSheet_def, exp_log hz0, h.1, h.2]

/-! ### Algebraic, trigonometric, and conjugation identities -/

private lemma exp_neg_mul_I (z : ℂ) : exp (-(z * I)) = cos z - sin z * I := by
  have h := exp_mul_I (-z); rw [cos_neg, sin_neg, neg_mul] at h; simpa [sub_eq_add_neg] using h

private lemma inv_two_mul_I : (1 : ℂ) / (2 * I) = -(I / 2) := by rw [one_div, mul_inv, inv_I]; ring

private lemma sin_eq_exp_sub (z : ℂ) :
    sin z = -(I / 2) * (exp (z * I) - exp (-(z * I))) := by
  rw [exp_mul_I, exp_neg_mul_I]; ring_nf; simp only [I_sq]; ring

private lemma cos_eq_exp_add (z : ℂ) : cos z = (1 / 2) * (exp (z * I) + exp (-(z * I))) := by
  rw [exp_mul_I, exp_neg_mul_I]; ring

private lemma sheet_trig_aux_decomp (a w : ℂ) :
    genTrigAuxFSheet a w * cos (exp w) + genTrigAuxGSheet a w * sin (exp w) =
        genSinIntegralSheet a w ∧
      -genTrigAuxFSheet a w * sin (exp w) + genTrigAuxGSheet a w * cos (exp w) =
        genCosIntegralSheet a w := by
  rw [genSinIntegralSheet_def, genCosIntegralSheet_def, genTrigAuxFSheet_def,
    genTrigAuxGSheet_def, cos_eq_exp_add, sin_eq_exp_sub, inv_two_mul_I, exp_sub, exp_add]
  simp_rw [exp_neg]
  constructor
  · field_simp [exp_ne_zero _]; ring_nf
  · field_simp [exp_ne_zero _]; ring_nf; simp [I_sq]; ring

/-- Trigonometric decomposition of `genSinIntegralSheet`. -/
theorem genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin (a w : ℂ) :
    genSinIntegralSheet a w = genTrigAuxFSheet a w * Complex.cos (Complex.exp w) +
      genTrigAuxGSheet a w * Complex.sin (Complex.exp w) := (sheet_trig_aux_decomp a w).1.symm

/-- Trigonometric decomposition of `genCosIntegralSheet`. -/
theorem genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos (a w : ℂ) :
    genCosIntegralSheet a w = -genTrigAuxFSheet a w * Complex.sin (Complex.exp w) +
      genTrigAuxGSheet a w * Complex.cos (Complex.exp w) := (sheet_trig_aux_decomp a w).2.symm

/-- Representation of `genTrigAuxFSheet` via `genSinIntegralSheet` and `genCosIntegralSheet`. -/
theorem genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin (a w : ℂ) :
    genTrigAuxFSheet a w = genSinIntegralSheet a w * Complex.cos (Complex.exp w) -
      genCosIntegralSheet a w * Complex.sin (Complex.exp w) := by
  rw [genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin,
    genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos]
  linear_combination -genTrigAuxFSheet a w * cos_sq_add_sin_sq (exp w)

/-- Representation of `genTrigAuxGSheet` via `genSinIntegralSheet` and `genCosIntegralSheet`. -/
theorem genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos (a w : ℂ) :
    genTrigAuxGSheet a w = genSinIntegralSheet a w * Complex.sin (Complex.exp w) +
      genCosIntegralSheet a w * Complex.cos (Complex.exp w) := by
  rw [genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin,
    genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos]
  linear_combination -genTrigAuxGSheet a w * cos_sq_add_sin_sq (exp w)

/-- Principal-branch decomposition of `genSinIntegral a z` for `z ≠ 0`. -/
theorem genSinIntegral_eq_genTrigAuxF_cos_add_genTrigAuxG_sin (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genSinIntegral a z = genTrigAuxF a z * Complex.cos z + genTrigAuxG a z * Complex.sin z := by
  rw [genSinIntegral_of_ne_zero a hz, genTrigAuxF_of_ne_zero a hz, genTrigAuxG_of_ne_zero a hz,
    genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin, exp_log hz]

/-- Principal-branch decomposition of `genCosIntegral a z` for `z ≠ 0`. -/
theorem genCosIntegral_eq_neg_genTrigAuxF_sin_add_genTrigAuxG_cos (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genCosIntegral a z = -genTrigAuxF a z * Complex.sin z + genTrigAuxG a z * Complex.cos z := by
  rw [genCosIntegral_of_ne_zero a hz, genTrigAuxF_of_ne_zero a hz, genTrigAuxG_of_ne_zero a hz,
    genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos, exp_log hz]

/-- Principal-branch representation of `genTrigAuxF a z` for `z ≠ 0`. -/
theorem genTrigAuxF_eq_genSinIntegral_cos_sub_genCosIntegral_sin (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genTrigAuxF a z = genSinIntegral a z * Complex.cos z - genCosIntegral a z * Complex.sin z := by
  rw [genSinIntegral_of_ne_zero a hz, genCosIntegral_of_ne_zero a hz, genTrigAuxF_of_ne_zero a hz,
    genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin, exp_log hz]

/-- Principal-branch representation of `genTrigAuxG a z` for `z ≠ 0`. -/
theorem genTrigAuxG_eq_genSinIntegral_sin_add_genCosIntegral_cos (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genTrigAuxG a z = genSinIntegral a z * Complex.sin z + genCosIntegral a z * Complex.cos z := by
  rw [genSinIntegral_of_ne_zero a hz, genCosIntegral_of_ne_zero a hz, genTrigAuxG_of_ne_zero a hz,
    genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos, exp_log hz]

/-- Complex combination `genCosIntegralSheet + I * genSinIntegralSheet`. -/
theorem genCosIntegralSheet_add_I_mul_genSinIntegralSheet (a w : ℂ) :
    genCosIntegralSheet a w + Complex.I * genSinIntegralSheet a w =
      Complex.exp (Real.pi / 2 * Complex.I * a) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) := by
  rw [genCosIntegralSheet_def, genSinIntegralSheet_def, inv_two_mul_I]; ring_nf; simp [I_sq]; ring

/-- Complex combination `genTrigAuxGSheet + I * genTrigAuxFSheet`. -/
theorem genTrigAuxGSheet_add_I_mul_genTrigAuxFSheet (a w : ℂ) :
    genTrigAuxGSheet a w + Complex.I * genTrigAuxFSheet a w =
      Complex.exp (Real.pi / 2 * Complex.I * a - Complex.exp w * Complex.I) *
        Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) := by
  rw [genTrigAuxGSheet_def, genTrigAuxFSheet_def, inv_two_mul_I]; ring_nf; simp [I_sq]; ring

private lemma sq_add_sq_of_add_I_mul {x y a b u v : ℂ} (huv : u * v = 1)
    (hp : y + I * x = u * a) (hm : y - I * x = v * b) : x ^ 2 + y ^ 2 = a * b := by
  have hmul := congrArg₂ (· * ·) hp hm
  rw [mul_mul_mul_comm, huv, one_mul] at hmul; rw [← hmul]; ring_nf; simp only [I_sq]; ring

/-- Sum of squares of `genTrigAuxFSheet` and `genTrigAuxGSheet`. -/
theorem genTrigAuxFSheet_sq_add_genTrigAuxGSheet_sq (a w : ℂ) :
    genTrigAuxFSheet a w ^ 2 + genTrigAuxGSheet a w ^ 2 =
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I) :=
  sq_add_sq_of_add_I_mul (by rw [← exp_add, show Real.pi / 2 * I * a - exp w * I +
      (-(Real.pi / 2 * I * a) + exp w * I) = 0 by ring, exp_zero])
    (genTrigAuxGSheet_add_I_mul_genTrigAuxFSheet a w)
    (by rw [genTrigAuxGSheet_def, genTrigAuxFSheet_def, inv_two_mul_I]; ring_nf; simp [I_sq]; ring)

/-- Sum of squares of `genSinIntegralSheet` and `genCosIntegralSheet`. -/
theorem genSinIntegralSheet_sq_add_genCosIntegralSheet_sq (a w : ℂ) :
    genSinIntegralSheet a w ^ 2 + genCosIntegralSheet a w ^ 2 =
      Complex.upperGammaSheet a (w - Real.pi / 2 * Complex.I) *
        Complex.upperGammaSheet a (w + Real.pi / 2 * Complex.I) :=
  sq_add_sq_of_add_I_mul (by rw [← exp_add, add_neg_cancel, exp_zero])
    (genCosIntegralSheet_add_I_mul_genSinIntegralSheet a w)
    (by
      rw [genCosIntegralSheet_def, genSinIntegralSheet_def, inv_two_mul_I]; ring_nf
      simp [I_sq]; ring)

/-- Equality of sums of squares: `f^2 + g^2 = Si^2 + Ci^2`. -/
theorem genTrigAuxFSheet_sq_add_genTrigAuxGSheet_sq_eq (a w : ℂ) :
    genTrigAuxFSheet a w ^ 2 + genTrigAuxGSheet a w ^ 2 =
      genSinIntegralSheet a w ^ 2 + genCosIntegralSheet a w ^ 2 :=
  (genTrigAuxFSheet_sq_add_genTrigAuxGSheet_sq a w).trans
    (genSinIntegralSheet_sq_add_genCosIntegralSheet_sq a w).symm

/-- Schwarz conjugation symmetry of `genSinIntegralSheet`. -/
theorem genSinIntegralSheet_conj (a w : ℂ) : genSinIntegralSheet (starRingEnd ℂ a)
    (starRingEnd ℂ w) = starRingEnd ℂ (genSinIntegralSheet a w) := by
  simp only [genSinIntegralSheet_def, map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add,
    map_neg, conj_ofReal, conj_I, ← exp_conj, ← upperGammaSheet_conj]; ring_nf

/-- Schwarz conjugation symmetry of `genCosIntegralSheet`. -/
theorem genCosIntegralSheet_conj (a w : ℂ) : genCosIntegralSheet (starRingEnd ℂ a)
    (starRingEnd ℂ w) = starRingEnd ℂ (genCosIntegralSheet a w) := by
  simp only [genCosIntegralSheet_def, map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add,
    map_neg, conj_ofReal, conj_I, ← exp_conj, ← upperGammaSheet_conj]; ring_nf

/-- Schwarz conjugation symmetry of `genTrigAuxFSheet`. -/
theorem genTrigAuxFSheet_conj (a w : ℂ) : genTrigAuxFSheet (starRingEnd ℂ a)
    (starRingEnd ℂ w) = starRingEnd ℂ (genTrigAuxFSheet a w) := by
  simp only [genTrigAuxFSheet_def, map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add,
    map_neg, conj_ofReal, conj_I, ← exp_conj, ← upperGammaSheet_conj]; ring_nf

/-- Schwarz conjugation symmetry of `genTrigAuxGSheet`. -/
theorem genTrigAuxGSheet_conj (a w : ℂ) : genTrigAuxGSheet (starRingEnd ℂ a)
    (starRingEnd ℂ w) = starRingEnd ℂ (genTrigAuxGSheet a w) := by
  simp only [genTrigAuxGSheet_def, map_mul, map_div₀, map_one, map_ofNat, map_sub, map_add,
    map_neg, conj_ofReal, conj_I, ← exp_conj, ← upperGammaSheet_conj]; ring_nf

private lemma im_principal_ofReal_eq_zero {F Fs : ℂ → ℂ → ℂ}
    (h0 : ∀ a : ℝ, (F (a : ℂ) 0).im = 0)
    (hnz : ∀ a : ℝ, ∀ {z : ℂ}, z ≠ 0 → F (a : ℂ) z = Fs (a : ℂ) (log z))
    (hconj : ∀ a w, Fs (starRingEnd ℂ a) (starRingEnd ℂ w) = starRingEnd ℂ (Fs a w))
    (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : (F (a : ℂ) (x : ℂ)).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simpa using h0 a
  · rw [hnz a (ofReal_ne_zero.2 hx0.ne'), ← ofReal_log hx]
    exact conj_eq_iff_im.1 (by simpa only [conj_ofReal] using (hconj (a : ℂ) (Real.log x : ℂ)).symm)

/-- For real `a : ℝ` and `x ≥ 0`, `genSinIntegral a x` is real-valued. -/
theorem genSinIntegral_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (genSinIntegral (a : ℂ) (x : ℂ)).im = 0 :=
  im_principal_ofReal_eq_zero (fun a ↦ by
    rw [genSinIntegral_zero_right]; split_ifs
    · simp [Gamma_ofReal, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ← ofReal_sin]
    · exact zero_im) (fun a _ hz ↦ genSinIntegral_of_ne_zero _ hz) genSinIntegralSheet_conj a hx

/-- For real `a : ℝ` and `x ≥ 0`, `genCosIntegral a x` is real-valued. -/
theorem genCosIntegral_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (genCosIntegral (a : ℂ) (x : ℂ)).im = 0 :=
  im_principal_ofReal_eq_zero (fun a ↦ by
    rw [genCosIntegral_zero_right]; split_ifs
    · simp [Gamma_ofReal, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ← ofReal_cos]
    · exact zero_im) (fun a _ hz ↦ genCosIntegral_of_ne_zero _ hz) genCosIntegralSheet_conj a hx

/-- For real `a : ℝ` and `x ≥ 0`, `genTrigAuxF a x` is real-valued. -/
theorem genTrigAuxF_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (genTrigAuxF (a : ℂ) (x : ℂ)).im = 0 :=
  im_principal_ofReal_eq_zero (fun _ ↦ by simp) (fun a _ hz ↦ genTrigAuxF_of_ne_zero _ hz)
    genTrigAuxFSheet_conj a hx

/-- For real `a : ℝ` and `x ≥ 0`, `genTrigAuxG a x` is real-valued. -/
theorem genTrigAuxG_im_eq_zero (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (genTrigAuxG (a : ℂ) (x : ℂ)).im = 0 :=
  im_principal_ofReal_eq_zero (fun _ ↦ by simp) (fun a _ hz ↦ genTrigAuxG_of_ne_zero _ hz)
    genTrigAuxGSheet_conj a hx

private lemma exp_neg_pi_div_two_mul_I' : exp (-(Real.pi / 2 * I)) = -I := by
  rw [exp_neg, exp_pi_div_two_mul_I, inv_I]

private lemma exp_sub_pi_div_two_mul_I (w : ℂ) : exp (w - Real.pi / 2 * I) = -(I * exp w) := by
  rw [sub_eq_add_neg, exp_add, exp_neg_pi_div_two_mul_I']; ring

private lemma exp_add_pi_div_two_mul_I (w : ℂ) : exp (w + Real.pi / 2 * I) = I * exp w := by
  rw [exp_add, exp_pi_div_two_mul_I]; ring

/-- Special value at `a = 1`: `genSinIntegralSheet 1 w = Complex.cos (Complex.exp w)`. -/
@[simp] theorem genSinIntegralSheet_one_left (w : ℂ) :
    genSinIntegralSheet 1 w = Complex.cos (Complex.exp w) := by
  rw [genSinIntegralSheet_def, mul_one, upperGammaSheet_one_left, upperGammaSheet_one_left,
    exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I', exp_sub_pi_div_two_mul_I,
    exp_add_pi_div_two_mul_I, neg_neg, cos_eq_exp_add, inv_two_mul_I, mul_comm I (exp w)]
  ring_nf; simp only [I_sq]; ring

/-- Special value at `a = 1`: `genCosIntegralSheet 1 w = -Complex.sin (Complex.exp w)`. -/
@[simp] theorem genCosIntegralSheet_one_left (w : ℂ) :
    genCosIntegralSheet 1 w = -Complex.sin (Complex.exp w) := by
  rw [genCosIntegralSheet_def, mul_one, upperGammaSheet_one_left, upperGammaSheet_one_left,
    exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I', exp_sub_pi_div_two_mul_I,
    exp_add_pi_div_two_mul_I, neg_neg, sin_eq_exp_sub, mul_comm I (exp w)]; ring

/-- Special value at `a = 1`: `genTrigAuxFSheet 1 w = 1`. -/
@[simp] theorem genTrigAuxFSheet_one_left (w : ℂ) : genTrigAuxFSheet 1 w = 1 := by
  rw [genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin,
    genSinIntegralSheet_one_left, genCosIntegralSheet_one_left]
  simpa only [neg_mul, sub_neg_eq_add, ← sq] using cos_sq_add_sin_sq (exp w)

/-- Special value at `a = 1`: `genTrigAuxGSheet 1 w = 0`. -/
@[simp] theorem genTrigAuxGSheet_one_left (w : ℂ) : genTrigAuxGSheet 1 w = 0 := by
  rw [genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos,
    genSinIntegralSheet_one_left, genCosIntegralSheet_one_left]; ring

/-- Principal-branch evaluation at `a = 1`: `genSinIntegral 1 z = Complex.cos z`. -/
@[simp] theorem genSinIntegral_one_left (z : ℂ) : genSinIntegral 1 z = Complex.cos z := by
  by_cases hz : z = 0
  · subst hz; simp [genSinIntegral_zero_right]
  · rw [genSinIntegral_of_ne_zero 1 hz, genSinIntegralSheet_one_left, exp_log hz]

/-- Principal-branch evaluation at `a = 1`: `genCosIntegral 1 z = -Complex.sin z`. -/
@[simp] theorem genCosIntegral_one_left (z : ℂ) : genCosIntegral 1 z = -Complex.sin z := by
  by_cases hz : z = 0
  · subst hz; simp [genCosIntegral_zero_right]
  · rw [genCosIntegral_of_ne_zero 1 hz, genCosIntegralSheet_one_left, exp_log hz]

/-- Principal-branch evaluation at `a = 1`: `genTrigAuxF 1 z = 1` for `z ≠ 0`. -/
theorem genTrigAuxF_one_left {z : ℂ} (hz : z ≠ 0) : genTrigAuxF 1 z = 1 := by
  rw [genTrigAuxF_of_ne_zero 1 hz, genTrigAuxFSheet_one_left]

/-- Principal-branch evaluation at `a = 1`: `genTrigAuxG 1 z = 0`. -/
@[simp] theorem genTrigAuxG_one_left (z : ℂ) : genTrigAuxG 1 z = 0 := by
  by_cases hz : z = 0
  · subst hz; exact genTrigAuxG_zero_right 1
  · rw [genTrigAuxG_of_ne_zero 1 hz, genTrigAuxGSheet_one_left]

private lemma vMinus_add_one (a w : ℂ) :
    exp (Real.pi / 2 * I * (a + 1) - exp w * I) *
        upperGammaSheet (a + 1) (w - Real.pi / 2 * I) =
      I * a * (exp (Real.pi / 2 * I * a - exp w * I) *
        upperGammaSheet a (w - Real.pi / 2 * I)) + I * exp (a * w) := by
  have h1 : exp (Real.pi / 2 * I * (a + 1) - exp w * I) =
      I * exp (Real.pi / 2 * I * a - exp w * I) := by
    rw [show Real.pi / 2 * I * (a + 1) - exp w * I =
      Real.pi / 2 * I + (Real.pi / 2 * I * a - exp w * I) by ring, exp_add, exp_pi_div_two_mul_I]
  have h2 : exp (Real.pi / 2 * I * (a + 1) - exp w * I) *
      exp (a * (w - Real.pi / 2 * I) - exp (w - Real.pi / 2 * I)) = I * exp (a * w) := by
    rw [← exp_add, exp_sub_pi_div_two_mul_I, show Real.pi / 2 * I * (a + 1) - exp w * I +
        (a * (w - Real.pi / 2 * I) - -(I * exp w)) = Real.pi / 2 * I + a * w by ring,
      exp_add, exp_pi_div_two_mul_I]
  rw [upperGammaSheet_add_one, mul_add, h2, h1]; ring

private lemma vPlus_add_one (a w : ℂ) :
    exp (-(Real.pi / 2 * I * (a + 1)) + exp w * I) *
        upperGammaSheet (a + 1) (w + Real.pi / 2 * I) =
      -I * a * (exp (-(Real.pi / 2 * I * a) + exp w * I) *
        upperGammaSheet a (w + Real.pi / 2 * I)) - I * exp (a * w) := by
  have h1 : exp (-(Real.pi / 2 * I * (a + 1)) + exp w * I) =
      -I * exp (-(Real.pi / 2 * I * a) + exp w * I) := by
    rw [show -(Real.pi / 2 * I * (a + 1)) + exp w * I =
        -(Real.pi / 2 * I) + (-(Real.pi / 2 * I * a) + exp w * I) by ring,
      exp_add, exp_neg_pi_div_two_mul_I']
  have h2 : exp (-(Real.pi / 2 * I * (a + 1)) + exp w * I) *
      exp (a * (w + Real.pi / 2 * I) - exp (w + Real.pi / 2 * I)) = -I * exp (a * w) := by
    rw [← exp_add, exp_add_pi_div_two_mul_I, show -(Real.pi / 2 * I * (a + 1)) + exp w * I +
        (a * (w + Real.pi / 2 * I) - I * exp w) = -(Real.pi / 2 * I) + a * w by ring,
      exp_add, exp_neg_pi_div_two_mul_I']
  rw [upperGammaSheet_add_one, mul_add, h2, h1]; ring

/-- Parameter-shift recurrence for `genTrigAuxFSheet`. -/
theorem genTrigAuxFSheet_add_one (a w : ℂ) :
    genTrigAuxFSheet (a + 1) w = a * genTrigAuxGSheet a w + Complex.exp (a * w) := by
  rw [genTrigAuxFSheet_def, genTrigAuxGSheet_def, vMinus_add_one, vPlus_add_one, inv_two_mul_I]
  ring_nf; simp only [I_sq]; ring

/-- Parameter-shift recurrence for `genTrigAuxGSheet`. -/
theorem genTrigAuxGSheet_add_one (a w : ℂ) :
    genTrigAuxGSheet (a + 1) w = -a * genTrigAuxFSheet a w := by
  rw [genTrigAuxGSheet_def, genTrigAuxFSheet_def, vMinus_add_one, vPlus_add_one, inv_two_mul_I]
  ring

/-- Parameter-shift recurrence for `genSinIntegralSheet`. -/
theorem genSinIntegralSheet_add_one (a w : ℂ) : genSinIntegralSheet (a + 1) w =
    a * genCosIntegralSheet a w + Complex.exp (a * w) * Complex.cos (Complex.exp w) := by
  rw [genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin,
    genTrigAuxFSheet_add_one, genTrigAuxGSheet_add_one,
    genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos]; ring

/-- Parameter-shift recurrence for `genCosIntegralSheet`. -/
theorem genCosIntegralSheet_add_one (a w : ℂ) : genCosIntegralSheet (a + 1) w =
    -a * genSinIntegralSheet a w - Complex.exp (a * w) * Complex.sin (Complex.exp w) := by
  rw [genCosIntegralSheet_eq_neg_genTrigAuxFSheet_sin_add_genTrigAuxGSheet_cos,
    genTrigAuxFSheet_add_one, genTrigAuxGSheet_add_one,
    genSinIntegralSheet_eq_genTrigAuxFSheet_cos_add_genTrigAuxGSheet_sin]; ring

/-! ### Complex derivatives and holomorphy -/

private lemma hasDerivAt_uMinus (a w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ exp (Real.pi / 2 * I * a) * upperGammaSheet a (u - Real.pi / 2 * I))
      (-exp (a * w + exp w * I)) w := by
  refine (((hasDerivAt_upperGammaSheet a (w - Real.pi / 2 * I)).comp w
    ((hasDerivAt_id w).sub_const _)).const_mul _).congr_deriv ?_
  rw [mul_one, mul_neg, ← exp_add, exp_sub_pi_div_two_mul_I]; congr 1; congr 1; ring

private lemma hasDerivAt_uPlus (a w : ℂ) :
    HasDerivAt
      (fun u : ℂ ↦ exp (-(Real.pi / 2 * I * a)) * upperGammaSheet a (u + Real.pi / 2 * I))
      (-exp (a * w - exp w * I)) w := by
  refine (((hasDerivAt_upperGammaSheet a (w + Real.pi / 2 * I)).comp w
    ((hasDerivAt_id w).add_const _)).const_mul _).congr_deriv ?_
  rw [mul_one, mul_neg, ← exp_add, exp_add_pi_div_two_mul_I]; congr 1; congr 1; ring

/-- Complex derivative of `w ↦ genSinIntegralSheet a w`. -/
theorem hasDerivAt_genSinIntegralSheet (a w : ℂ) : HasDerivAt (genSinIntegralSheet a)
    (-(Complex.exp (a * w) * Complex.sin (Complex.exp w))) w := by
  rw [funext (genSinIntegralSheet_def a)]
  refine (((hasDerivAt_uMinus a w).fun_sub (hasDerivAt_uPlus a w)).const_mul
    (1 / (2 * I))).congr_deriv ?_
  rw [sin_eq_exp_sub, inv_two_mul_I, exp_add,
    show a * w - exp w * I = a * w + -(exp w * I) by ring, exp_add]; ring

/-- Complex derivative of `w ↦ genCosIntegralSheet a w`. -/
theorem hasDerivAt_genCosIntegralSheet (a w : ℂ) : HasDerivAt (genCosIntegralSheet a)
    (-(Complex.exp (a * w) * Complex.cos (Complex.exp w))) w := by
  rw [funext (genCosIntegralSheet_def a)]
  refine (((hasDerivAt_uMinus a w).fun_add (hasDerivAt_uPlus a w)).const_mul (1 / 2)).congr_deriv
    ?_
  rw [cos_eq_exp_add, exp_add, show a * w - exp w * I = a * w + -(exp w * I) by ring, exp_add]; ring

/-- Complex derivative of `w ↦ genTrigAuxFSheet a w`. -/
theorem hasDerivAt_genTrigAuxFSheet (a w : ℂ) :
    HasDerivAt (genTrigAuxFSheet a) (-Complex.exp w * genTrigAuxGSheet a w) w := by
  rw [funext (genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin a)]
  refine (((hasDerivAt_genSinIntegralSheet a w).fun_mul
      ((hasDerivAt_cos (exp w)).comp w (hasDerivAt_exp w))).fun_sub
    ((hasDerivAt_genCosIntegralSheet a w).fun_mul
      ((hasDerivAt_sin (exp w)).comp w (hasDerivAt_exp w)))).congr_deriv ?_
  rw [genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos]
  simp only [Function.comp_apply]; ring

/-- Complex derivative of `w ↦ genTrigAuxGSheet a w`. -/
theorem hasDerivAt_genTrigAuxGSheet (a w : ℂ) : HasDerivAt (genTrigAuxGSheet a)
    (Complex.exp w * genTrigAuxFSheet a w - Complex.exp (a * w)) w := by
  rw [funext (genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos a)]
  refine (((hasDerivAt_genSinIntegralSheet a w).fun_mul
      ((hasDerivAt_sin (exp w)).comp w (hasDerivAt_exp w))).fun_add
    ((hasDerivAt_genCosIntegralSheet a w).fun_mul
      ((hasDerivAt_cos (exp w)).comp w (hasDerivAt_exp w)))).congr_deriv ?_
  rw [genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin]
  simp only [Function.comp_apply]; linear_combination -exp (a * w) * cos_sq_add_sin_sq (exp w)

/-- `w ↦ genSinIntegralSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genSinIntegralSheet_right (a : ℂ) :
    Differentiable ℂ (genSinIntegralSheet a) :=
  fun w ↦ (hasDerivAt_genSinIntegralSheet a w).differentiableAt

/-- `w ↦ genCosIntegralSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genCosIntegralSheet_right (a : ℂ) :
    Differentiable ℂ (genCosIntegralSheet a) :=
  fun w ↦ (hasDerivAt_genCosIntegralSheet a w).differentiableAt

/-- `w ↦ genTrigAuxFSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genTrigAuxFSheet_right (a : ℂ) :
    Differentiable ℂ (genTrigAuxFSheet a) :=
  fun w ↦ (hasDerivAt_genTrigAuxFSheet a w).differentiableAt

/-- `w ↦ genTrigAuxGSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genTrigAuxGSheet_right (a : ℂ) :
    Differentiable ℂ (genTrigAuxGSheet a) :=
  fun w ↦ (hasDerivAt_genTrigAuxGSheet a w).differentiableAt

/-- `a ↦ genSinIntegralSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genSinIntegralSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ genSinIntegralSheet a w) :=
  by simp_rw [genSinIntegralSheet_def]; fun_prop

/-- `a ↦ genCosIntegralSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genCosIntegralSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ genCosIntegralSheet a w) :=
  by simp_rw [genCosIntegralSheet_def]; fun_prop

/-- `a ↦ genTrigAuxFSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genTrigAuxFSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ genTrigAuxFSheet a w) :=
  by simp_rw [genTrigAuxFSheet_def]; fun_prop

/-- `a ↦ genTrigAuxGSheet a w` is entire on `ℂ`. -/
@[fun_prop] theorem differentiable_genTrigAuxGSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ genTrigAuxGSheet a w) :=
  by simp_rw [genTrigAuxGSheet_def]; fun_prop

private lemma exp_mul_log_mul_inv {a z : ℂ} (hz0 : z ≠ 0) :
    exp (a * log z) * z⁻¹ = z ^ (a - 1) := by
  rw [mul_comm a (log z), ← cpow_def_of_ne_zero hz0, ← cpow_neg_one z, ← cpow_add a (-1) hz0,
    sub_eq_add_neg]

private lemma hasDerivAt_of_eq_sheet {F Fs : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hF : ∀ u : ℂ, u ≠ 0 → F u = Fs (log u)) {d : ℂ} (hd : HasDerivAt Fs d (log z)) :
    HasDerivAt F (d * z⁻¹) z :=
  (hd.comp z (hasDerivAt_log hz)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun _ hu ↦ hF _ (slitPlane_ne_zero hu))

/-- Complex derivative of `genSinIntegral a` on `Complex.slitPlane`. -/
theorem hasDerivAt_genSinIntegral {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (genSinIntegral a) (-(z ^ (a - 1) * Complex.sin z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_of_eq_sheet hz (fun _ hu ↦ genSinIntegral_of_ne_zero a hu)
    (hasDerivAt_genSinIntegralSheet a (log z))).congr_deriv ?_
  rw [exp_log hz0]; linear_combination -sin z * exp_mul_log_mul_inv (a := a) hz0

/-- Complex derivative of `genCosIntegral a` on `Complex.slitPlane`. -/
theorem hasDerivAt_genCosIntegral {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (genCosIntegral a) (-(z ^ (a - 1) * Complex.cos z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_of_eq_sheet hz (fun _ hu ↦ genCosIntegral_of_ne_zero a hu)
    (hasDerivAt_genCosIntegralSheet a (log z))).congr_deriv ?_
  rw [exp_log hz0]; linear_combination -cos z * exp_mul_log_mul_inv (a := a) hz0

/-- Complex derivative of `genTrigAuxF a` on `Complex.slitPlane`. -/
theorem hasDerivAt_genTrigAuxF {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (genTrigAuxF a) (-genTrigAuxG a z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_of_eq_sheet hz (fun _ hu ↦ genTrigAuxF_of_ne_zero a hu)
    (hasDerivAt_genTrigAuxFSheet a (log z))).congr_deriv ?_
  rw [exp_log hz0, genTrigAuxG_of_ne_zero a hz0]; field_simp [hz0]

/-- Complex derivative of `genTrigAuxG a` on `Complex.slitPlane`. -/
theorem hasDerivAt_genTrigAuxG {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (genTrigAuxG a) (genTrigAuxF a z - z ^ (a - 1)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_of_eq_sheet hz (fun _ hu ↦ genTrigAuxG_of_ne_zero a hu)
    (hasDerivAt_genTrigAuxGSheet a (log z))).congr_deriv ?_
  rw [exp_log hz0, genTrigAuxF_of_ne_zero a hz0, sub_mul, mul_comm z, mul_assoc _ z,
    mul_inv_cancel₀ hz0, mul_one, exp_mul_log_mul_inv hz0]

/-- `genSinIntegral a` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_genSinIntegral_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (genSinIntegral a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_genSinIntegral hz).differentiableAt.differentiableWithinAt

/-- `genCosIntegral a` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_genCosIntegral_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (genCosIntegral a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_genCosIntegral hz).differentiableAt.differentiableWithinAt

/-- `genTrigAuxF a` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_genTrigAuxF_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (genTrigAuxF a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_genTrigAuxF hz).differentiableAt.differentiableWithinAt

/-- `genTrigAuxG a` is holomorphic on `Complex.slitPlane`. -/
@[fun_prop] theorem differentiableOn_genTrigAuxG_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (genTrigAuxG a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_genTrigAuxG hz).differentiableAt.differentiableWithinAt

/-! ### Monodromy and negative-integer limits -/

/-- Monodromy formula for `genSinIntegralSheet` when `a ∉ -ℕ`. -/
theorem genSinIntegralSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ))
    (w : ℂ) (m : ℤ) : genSinIntegralSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genSinIntegralSheet a w +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) *
          Complex.Gamma a * Complex.sin ((Real.pi : ℂ) / 2 * a) := by
  rw [genSinIntegralSheet_def, add_sub_right_comm, add_right_comm,
    upperGammaSheet_add_two_pi_I_mul_int ha, upperGammaSheet_add_two_pi_I_mul_int ha,
    genSinIntegralSheet_def, sin_eq_exp_sub, inv_two_mul_I, mul_right_comm ((Real.pi : ℂ) / 2) a I]
  ring

/-- Monodromy formula for `genCosIntegralSheet` when `a ∉ -ℕ`. -/
theorem genCosIntegralSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ))
    (w : ℂ) (m : ℤ) : genCosIntegralSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genCosIntegralSheet a w +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) *
          Complex.Gamma a * Complex.cos ((Real.pi : ℂ) / 2 * a) := by
  rw [genCosIntegralSheet_def, add_sub_right_comm, add_right_comm,
    upperGammaSheet_add_two_pi_I_mul_int ha, upperGammaSheet_add_two_pi_I_mul_int ha,
    genCosIntegralSheet_def, cos_eq_exp_add, mul_right_comm ((Real.pi : ℂ) / 2) a I]
  ring

private lemma exp_add_two_pi_I_mul_int (w : ℂ) (m : ℤ) :
    exp (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) = exp w := by
  rw [exp_add, mul_comm (2 * (Real.pi : ℂ) * I) (m : ℂ), exp_intCast_mul, exp_two_pi_mul_I,
    one_zpow, mul_one]

/-- Monodromy formula for `genTrigAuxFSheet` when `a ∉ -ℕ`. -/
theorem genTrigAuxFSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ))
    (w : ℂ) (m : ℤ) : genTrigAuxFSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genTrigAuxFSheet a w +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) *
          Complex.Gamma a * Complex.sin ((Real.pi : ℂ) / 2 * a - Complex.exp w) := by
  rw [genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin,
    exp_add_two_pi_I_mul_int, genSinIntegralSheet_add_two_pi_I_mul_int ha,
    genCosIntegralSheet_add_two_pi_I_mul_int ha,
    genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin, sin_sub]; ring

/-- Monodromy formula for `genTrigAuxGSheet` when `a ∉ -ℕ`. -/
theorem genTrigAuxGSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ))
    (w : ℂ) (m : ℤ) : genTrigAuxGSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genTrigAuxGSheet a w +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) *
          Complex.Gamma a * Complex.cos ((Real.pi : ℂ) / 2 * a - Complex.exp w) := by
  rw [genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos,
    exp_add_two_pi_I_mul_int, genSinIntegralSheet_add_two_pi_I_mul_int ha,
    genCosIntegralSheet_add_two_pi_I_mul_int ha,
    genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos, cos_sub]; ring

private lemma gamma_add_nat_add_one (a : ℂ) (n : ℕ) (ha : ∀ k ≤ n, a + (k : ℂ) ≠ 0) :
    Gamma (a + (n : ℂ) + 1) = (∏ k ∈ Finset.range (n + 1), (a + (k : ℂ))) * Gamma a := by
  induction n with
  | zero => simpa using Gamma_add_one a (by simpa using ha 0 le_rfl)
  | succ n ih =>
    have hn1 : a + (n : ℂ) + 1 ≠ 0 := fun h ↦
      ha (n + 1) le_rfl (by push_cast; linear_combination h)
    rw [Finset.prod_range_succ, Nat.cast_succ,
      show a + ((n : ℂ) + 1) + 1 = (a + (n : ℂ) + 1) + 1 by ring, Gamma_add_one _ hn1,
      show a + ((n : ℂ) + 1) = a + (n : ℂ) + 1 by ring, ih (fun k hk ↦ ha k (Nat.le_succ_of_le hk))]
    ring

private lemma prod_range_neg_nat_add (n : ℕ) :
    (∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ))) = (-1 : ℂ) ^ n * (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Finset.prod_congr rfl (fun k _ ↦ by
      push_cast; ring : ∀ k ∈ Finset.range n,
        (-((n + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ)) = -(n : ℂ) + (k : ℂ)), ih]; push_cast; ring

private lemma eventually_ne_neg_nat_nhdsNE (n : ℕ) :
    ∀ᶠ a : ℂ in 𝓝[≠] (-(n : ℂ)), ∀ k : ℕ, a ≠ -(k : ℂ) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ) (Metric.ball_mem_nhds _ one_half_pos)]
    with a ha_ne ha_ball k hak
  rcases eq_or_ne k n with rfl | hkn
  · exact ha_ne hak
  · have hnorm : ‖a - -(n : ℂ)‖ = |(n : ℝ) - (k : ℝ)| := by
      rw [hak, show -(k : ℂ) - -(n : ℂ) = (((n : ℝ) - (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs]
    have h1 : (1 : ℤ) ≤ |(n : ℤ) - (k : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 (Int.ofNat_inj.ne.2 hkn.symm))
    linarith [mem_ball_iff_norm.1 ha_ball, (by exact_mod_cast h1 : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)|)]

private lemma exp_two_pi_I_mul_int_neg_nat (n : ℕ) (m : ℤ) :
    exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * -(n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * I * (m : ℂ) * -(n : ℂ) =
      ((-m * (n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
    exp_intCast_mul, exp_two_pi_mul_I, one_zpow]

private lemma tendsto_one_sub_exp_mul_Gamma_neg_nat (n : ℕ) (m : ℤ) :
    Tendsto (fun a : ℂ ↦ (1 - exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a)) * Gamma a)
      (𝓝[≠] (-(n : ℂ)))
      (𝓝 (-2 * (Real.pi : ℂ) * I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
  have heq : (fun a : ℂ ↦ (1 - exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a)) * Gamma a) =ᶠ[
      𝓝[≠] (-(n : ℂ))]
      fun a ↦ -((exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) - 1) / (a - -(n : ℂ))) *
        (Gamma (a + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (a + (k : ℂ))) := by
    filter_upwards [eventually_ne_neg_nat_nhdsNE n] with a ha
    have ha_le : ∀ k ≤ n, a + (k : ℂ) ≠ 0 := fun k _ h0 ↦ ha k (eq_neg_of_add_eq_zero_left h0)
    have hprod_ne : (∏ k ∈ Finset.range n, (a + (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k hk ↦ ha_le k (Finset.mem_range.1 hk).le
    have hGam := gamma_add_nat_add_one a n ha_le
    rw [Finset.prod_range_succ] at hGam
    rw [show Gamma a = Gamma (a + (n : ℂ) + 1) /
        ((∏ k ∈ Finset.range n, (a + (k : ℂ))) * (a + (n : ℂ))) by
      rw [hGam]; field_simp [hprod_ne, ha_le n le_rfl],
      show a - -(n : ℂ) = a + (n : ℂ) by ring]
    field_simp [hprod_ne, ha_le n le_rfl]; ring
  have hexp_val := exp_two_pi_I_mul_int_neg_nat n m
  have hslope : Tendsto
      (fun a : ℂ ↦ -((exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) - 1) / (a - -(n : ℂ))))
      (𝓝[≠] (-(n : ℂ))) (𝓝 (-(2 * (Real.pi : ℂ) * I * (m : ℂ)))) :=
    ((hasDerivAt_iff_tendsto_slope.1 ((((hasDerivAt_id' (-(n : ℂ))).const_mul
      (2 * (Real.pi : ℂ) * I * (m : ℂ))).cexp).congr_deriv
      (by rw [hexp_val, mul_one, one_mul]))).neg).congr fun _ ↦ by
      simp only [slope_def_field, hexp_val]
  have hgam : Tendsto
      (fun a : ℂ ↦ Gamma (a + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (a + (k : ℂ)))
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n.factorial : ℂ))) := by
    have hsum1 : -(n : ℂ) + (n : ℂ) + 1 = (1 : ℂ) := by ring
    have hcont1 : ContinuousAt (fun a : ℂ ↦ Gamma (a + (n : ℂ) + 1)) (-(n : ℂ)) :=
      ((differentiableAt_Gamma (1 : ℂ) fun k h ↦ by
        have := congrArg re h; simp at this; linarith).continuousAt.comp_of_eq
        ((continuous_id.add continuous_const).add continuous_const).continuousAt hsum1)
    have hne : (∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ))) ≠ 0 := by
      rw [prod_range_neg_nat_add]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
    have hdiv : Tendsto (fun a : ℂ ↦ Gamma (a + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (a + (k : ℂ)))
        (𝓝[≠] (-(n : ℂ)))
        (𝓝 (Gamma (-(n : ℂ) + (n : ℂ) + 1) / ∏ k ∈ Finset.range n, (-(n : ℂ) + (k : ℂ)))) :=
      (hcont1.div (by fun_prop : Continuous fun a : ℂ ↦
        ∏ k ∈ Finset.range n, (a + (k : ℂ))).continuousAt hne).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ))
    rwa [hsum1, Gamma_one, prod_range_neg_nat_add, one_div, mul_inv,
      show ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n by
        rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> norm_num, ← div_eq_mul_inv] at hdiv
  simpa only [show -(2 * (Real.pi : ℂ) * I * (m : ℂ)) * ((-1 : ℂ) ^ n / (n.factorial : ℂ)) =
    -2 * (Real.pi : ℂ) * I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) by ring] using
    (hslope.mul hgam).congr' heq.symm

private lemma tendsto_sheet_monodromy_neg_nat_aux {F : ℂ → ℂ → ℂ} {T : ℂ → ℂ}
    (hcontT : Continuous T)
    (hmono : ∀ ⦃a : ℂ⦄, (∀ k : ℕ, a ≠ -(k : ℂ)) → ∀ (w : ℂ) (m : ℤ),
      F a (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) =
        exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * F a w +
          (1 - exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a)) * Gamma a * T a)
    (n : ℕ) (w : ℂ) (m : ℤ) :
    Tendsto (fun a : ℂ ↦ F a (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) -
        exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * F a w) (𝓝[≠] (-(n : ℂ)))
      (𝓝 (-2 * (Real.pi : ℂ) * I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        T (-(n : ℂ)))) := by
  have hev : (fun a : ℂ ↦ F a (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) -
        exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * F a w) =ᶠ[𝓝[≠] (-(n : ℂ))]
      fun a ↦ (1 - exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a)) * Gamma a * T a :=
    (eventually_ne_neg_nat_nhdsNE n).mono fun a ha ↦ by dsimp only; rw [hmono ha w m]; ring
  exact ((tendsto_one_sub_exp_mul_Gamma_neg_nat n m).mul
    (hcontT.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ)))).congr'
    hev.symm

private lemma sheet_monodromy_neg_nat_aux {F : ℂ → ℂ → ℂ} {T : ℂ → ℂ}
    (hdiff : ∀ w, Differentiable ℂ (fun a ↦ F a w)) (n : ℕ) (w : ℂ) (m : ℤ)
    (htend : Tendsto (fun a : ℂ ↦ F a (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) -
        exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * F a w) (𝓝[≠] (-(n : ℂ)))
      (𝓝 (-2 * (Real.pi : ℂ) * I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) * T (-(n : ℂ))))) :
    F (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) = F (-(n : ℂ)) w -
      2 * (Real.pi : ℂ) * I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) * T (-(n : ℂ)) := by
  have hcont : Continuous fun a : ℂ ↦ F a (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) -
      exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * F a w :=
    (hdiff _).continuous.sub
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul (hdiff w).continuous)
  have hlhs := (hcont.continuousAt (x := -(n : ℂ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {-(n : ℂ)}ᶜ))
  rw [exp_two_pi_I_mul_int_neg_nat, one_mul] at hlhs
  linear_combination tendsto_nhds_unique hlhs htend

/-- Limiting behavior of the monodromy jump for `genSinIntegralSheet` as `a → -(n : ℂ)`. -/
theorem tendsto_genSinIntegralSheet_monodromy_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    Tendsto (fun a : ℂ ↦ genSinIntegralSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genSinIntegralSheet a w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-1 : ℂ) ^ n /
        (n.factorial : ℂ) * Complex.sin ((Real.pi : ℂ) / 2 * (-(n : ℂ))))) :=
  tendsto_sheet_monodromy_neg_nat_aux (continuous_sin.comp (continuous_const.mul continuous_id))
    (fun _ ha w' m' ↦ genSinIntegralSheet_add_two_pi_I_mul_int ha w' m') n w m

/-- Limiting behavior of the monodromy jump for `genCosIntegralSheet` as `a → -(n : ℂ)`. -/
theorem tendsto_genCosIntegralSheet_monodromy_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    Tendsto (fun a : ℂ ↦ genCosIntegralSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * genCosIntegralSheet a w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-1 : ℂ) ^ n /
        (n.factorial : ℂ) * Complex.cos ((Real.pi : ℂ) / 2 * (-(n : ℂ))))) :=
  tendsto_sheet_monodromy_neg_nat_aux (continuous_cos.comp (continuous_const.mul continuous_id))
    (fun _ ha w' m' ↦ genCosIntegralSheet_add_two_pi_I_mul_int ha w' m') n w m

/-- Explicit monodromy formula for `genSinIntegralSheet` at `a = -(n : ℂ)`. -/
theorem genSinIntegralSheet_add_two_pi_I_mul_int_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    genSinIntegralSheet (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      genSinIntegralSheet (-(n : ℂ)) w - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        (-1 : ℂ) ^ n / (n.factorial : ℂ) * Complex.sin ((Real.pi : ℂ) / 2 * (-(n : ℂ))) :=
  sheet_monodromy_neg_nat_aux (T := fun a ↦ sin ((Real.pi : ℂ) / 2 * a))
    differentiable_genSinIntegralSheet_left n w m
    (tendsto_genSinIntegralSheet_monodromy_neg_nat n w m)

/-- Explicit monodromy formula for `genCosIntegralSheet` at `a = -(n : ℂ)`. -/
theorem genCosIntegralSheet_add_two_pi_I_mul_int_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    genCosIntegralSheet (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      genCosIntegralSheet (-(n : ℂ)) w - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        (-1 : ℂ) ^ n / (n.factorial : ℂ) * Complex.cos ((Real.pi : ℂ) / 2 * (-(n : ℂ))) :=
  sheet_monodromy_neg_nat_aux (T := fun a ↦ cos ((Real.pi : ℂ) / 2 * a))
    differentiable_genCosIntegralSheet_left n w m
    (tendsto_genCosIntegralSheet_monodromy_neg_nat n w m)

/-- Explicit monodromy formula for `genTrigAuxFSheet` at `a = -(n : ℂ)`. -/
theorem genTrigAuxFSheet_add_two_pi_I_mul_int_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    genTrigAuxFSheet (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      genTrigAuxFSheet (-(n : ℂ)) w -
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
          Complex.sin ((Real.pi : ℂ) / 2 * (-(n : ℂ)) - Complex.exp w) := by
  rw [genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin,
    exp_add_two_pi_I_mul_int, genSinIntegralSheet_add_two_pi_I_mul_int_neg_nat,
    genCosIntegralSheet_add_two_pi_I_mul_int_neg_nat,
    genTrigAuxFSheet_eq_genSinIntegralSheet_cos_sub_genCosIntegralSheet_sin, sin_sub]; ring

/-- Explicit monodromy formula for `genTrigAuxGSheet` at `a = -(n : ℂ)`. -/
theorem genTrigAuxGSheet_add_two_pi_I_mul_int_neg_nat (n : ℕ) (w : ℂ) (m : ℤ) :
    genTrigAuxGSheet (-(n : ℂ)) (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      genTrigAuxGSheet (-(n : ℂ)) w -
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (-1 : ℂ) ^ n / (n.factorial : ℂ) *
          Complex.cos ((Real.pi : ℂ) / 2 * (-(n : ℂ)) - Complex.exp w) := by
  rw [genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos,
    exp_add_two_pi_I_mul_int, genSinIntegralSheet_add_two_pi_I_mul_int_neg_nat,
    genCosIntegralSheet_add_two_pi_I_mul_int_neg_nat,
    genTrigAuxGSheet_eq_genSinIntegralSheet_sin_add_genCosIntegralSheet_cos, cos_sub]; ring

/-! ### Stieltjes integrals, positivity, and oscillatory integrals -/

private lemma abs_im_pm_pi_div_two_lt {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    |(w - Real.pi / 2 * I).im| < Real.pi ∧ |(w + Real.pi / 2 * I).im| < Real.pi := by
  rw [abs_lt] at hw; have him : (Real.pi / 2 * I : ℂ).im = Real.pi / 2 := by simp
  rw [abs_lt, abs_lt, sub_im, add_im, him]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma exp_mem_slitPlane_of_abs_im_lt_pi {u : ℂ} (hu : |u.im| < Real.pi) :
    exp u ∈ slitPlane := by
  have hu' := abs_lt.1 hu
  rw [exp_mem_slitPlane, (toIocMod_eq_self Real.two_pi_pos).2 ⟨hu'.1, by linarith [Real.pi_pos]⟩]
  exact hu'.2.ne

private lemma exp_two_mul_mem_slitPlane {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    exp (2 * w) ∈ slitPlane :=
  exp_mem_slitPlane_of_abs_im_lt_pi (by
    rw [show (2 * w).im = 2 * w.im by simp, abs_mul, abs_of_pos two_pos]; linarith)

private lemma stieltjes_one_add_exp_integrableOn {c u : ℂ} (hc : c.re < 1)
    (hu : exp u ∈ slitPlane) :
    IntegrableOn
      (fun s : ℝ ↦ (s : ℂ) ^ (-c) * (Real.exp (-s) : ℂ) / (1 + (s : ℂ) * exp (-u)))
      (Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ (-c) * (Real.exp (-s) : ℂ)) (Ioi (0 : ℝ)) :=
    (integrableOn_cpow_mul_exp_neg_Ioi_zero (s := 1 - c) (by simp [hc])).congr_fun
      (fun s _ ↦ by dsimp only; rw [sub_sub_cancel_left, ofReal_exp, ofReal_neg]) measurableSet_Ioi
  have hbase : IntegrableOn
      (fun s : ℝ ↦ ((s : ℂ) ^ (-c) * (Real.exp (-s) : ℂ)) * ((s : ℂ) + 1) ^ (-1 : ℂ))
      (Ioi (0 : ℝ)) :=
    (h0.bdd_mul (((TauCeti.continuousOn_ofReal_add_cpow_Ici one_mem_slitPlane (-1)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun s (hs : 0 < s) ↦ by
        rw [show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos (by linarith)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp))).congr
      (ae_of_all _ fun s ↦ mul_comm _ _)
  exact (((TauCeti.integrableOn_mul_ofReal_add_cpow_iff one_mem_slitPlane hu (-1)).1
    hbase).const_mul (exp u)).congr (ae_of_all _ fun s ↦ by
    have hmul : 1 + (s : ℂ) * exp (-u) = ((s : ℂ) + exp u) * exp (-u) := by
      rw [add_mul, ← exp_add, add_neg_cancel, exp_zero, add_comm]
    dsimp only; rw [div_eq_mul_inv, hmul, mul_inv, cpow_neg_one, exp_neg, inv_inv]; ring)

private lemma stieltjes_pair_add {w : ℂ} (hw : |w.im| < Real.pi / 2) (s : ℝ) :
    1 / (1 + (s : ℂ) * exp (-(w - Real.pi / 2 * I))) +
        1 / (1 + (s : ℂ) * exp (-(w + Real.pi / 2 * I))) =
      2 * exp (2 * w) / ((s : ℂ) ^ 2 + exp (2 * w)) := by
  have hd3 : (s : ℂ) ^ 2 + exp (2 * w) ≠ 0 := slitPlane_ne_zero (by
    simpa [ofReal_pow] using
      TauCeti.ofReal_add_mem_slitPlane (exp_two_mul_mem_slitPlane hw) (sq_nonneg s))
  have h2w : exp (2 * w) * exp (-w) ^ 2 = 1 := by
    rw [← exp_natCast_mul, Nat.cast_ofNat, ← exp_add, show 2 * w + 2 * -w = 0 by ring, exp_zero]
  have hden : (1 + (s : ℂ) * I * exp (-w)) * (1 - (s : ℂ) * I * exp (-w)) =
      ((s : ℂ) ^ 2 + exp (2 * w)) * exp (-w) ^ 2 := by
    calc _ = 1 + (s : ℂ) ^ 2 * exp (-w) ^ 2 := by
          linear_combination -(s : ℂ) ^ 2 * exp (-w) ^ 2 * I_sq
      _ = _ := by rw [add_mul, ← h2w]; ring
  have hne : (1 + (s : ℂ) * I * exp (-w)) * (1 - (s : ℂ) * I * exp (-w)) ≠ 0 :=
    hden ▸ mul_ne_zero hd3 (pow_ne_zero 2 (exp_ne_zero _))
  obtain ⟨hd1, hd2⟩ := mul_ne_zero_iff.1 hne
  have e1 : 1 + (s : ℂ) * exp (-(w - Real.pi / 2 * I)) = 1 + (s : ℂ) * I * exp (-w) := by
    rw [show -(w - Real.pi / 2 * I) = Real.pi / 2 * I + (-w) by ring, exp_add,
      exp_pi_div_two_mul_I]; ring
  have e2 : 1 + (s : ℂ) * exp (-(w + Real.pi / 2 * I)) = 1 - (s : ℂ) * I * exp (-w) := by
    rw [show -(w + Real.pi / 2 * I) = -(Real.pi / 2 * I) + (-w) by ring, exp_add,
      exp_neg_pi_div_two_mul_I']; ring
  rw [e1, e2, div_add_div _ _ hd1 hd2, div_eq_div_iff hne hd3, hden]
  linear_combination -2 * ((s : ℂ) ^ 2 + exp (2 * w)) * h2w

private lemma stieltjes_sheet_prefactors (a w : ℂ) :
    exp (Real.pi / 2 * I * a - exp w * I) *
        (exp ((a - 1) * (w - Real.pi / 2 * I) - exp (w - Real.pi / 2 * I)) / Gamma (1 - a)) =
      I * (exp ((a - 1) * w) / Gamma (1 - a)) ∧
    exp (-(Real.pi / 2 * I * a) + exp w * I) *
        (exp ((a - 1) * (w + Real.pi / 2 * I) - exp (w + Real.pi / 2 * I)) / Gamma (1 - a)) =
      -I * (exp ((a - 1) * w) / Gamma (1 - a)) := by
  refine ⟨?_, ?_⟩ <;> rw [mul_div_assoc', ← exp_add]
  · rw [exp_sub_pi_div_two_mul_I, show Real.pi / 2 * I * a - exp w * I +
      ((a - 1) * (w - Real.pi / 2 * I) - -(I * exp w)) = Real.pi / 2 * I + (a - 1) * w by ring,
      exp_add, exp_pi_div_two_mul_I, mul_div_assoc']
  · rw [exp_add_pi_div_two_mul_I, show -(Real.pi / 2 * I * a) + exp w * I +
      ((a - 1) * (w + Real.pi / 2 * I) - I * exp w) = -(Real.pi / 2 * I) + (a - 1) * w by ring,
      exp_add, exp_neg_pi_div_two_mul_I', mul_div_assoc']

/-- Stieltjes integral representation of `genTrigAuxFSheet` for `a.re < 1` and
`|w.im| < π / 2`. -/
theorem genTrigAuxFSheet_eq_stieltjes_integral {a w : ℂ} (ha : a.re < 1)
    (hw : |w.im| < Real.pi / 2) :
    genTrigAuxFSheet a w = Complex.exp ((a + 1) * w) / Complex.Gamma (1 - a) *
      ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (-a) * Real.exp (-s) / ((s : ℂ) ^ 2 + Complex.exp (2 * w)) := by
  obtain ⟨hw1, hw2⟩ := abs_im_pm_pi_div_two_lt hw
  have hint1 := stieltjes_one_add_exp_integrableOn ha (exp_mem_slitPlane_of_abs_im_lt_pi hw1)
  have hint2 := stieltjes_one_add_exp_integrableOn ha (exp_mem_slitPlane_of_abs_im_lt_pi hw2)
  obtain ⟨hp1, hp2⟩ := stieltjes_sheet_prefactors a w
  rw [genTrigAuxFSheet_def, upperGammaSheet_eq_stieltjes_integral ha hw1,
    upperGammaSheet_eq_stieltjes_integral ha hw2, ← mul_assoc, hp1, ← mul_assoc, hp2,
    mul_assoc I, mul_assoc (-I),
    show ∀ x y z : ℂ, I * (x * y) - -I * (x * z) = (I * x) * (y + z) by intros; ring,
    ← integral_add hint1 hint2]
  have hcomb : (∫ s in Ioi (0 : ℝ),
      ((s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ) / (1 + (s : ℂ) * exp (-(w - Real.pi / 2 * I))) +
       (s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ) / (1 + (s : ℂ) * exp (-(w + Real.pi / 2 * I))))) =
      2 * exp (2 * w) * ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (-a) * Real.exp (-s) / ((s : ℂ) ^ 2 + exp (2 * w)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    calc _ = ((s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ)) *
          (1 / (1 + (s : ℂ) * exp (-(w - Real.pi / 2 * I))) +
           1 / (1 + (s : ℂ) * exp (-(w + Real.pi / 2 * I)))) := by ring
      _ = _ := by rw [stieltjes_pair_add hw s]; ring
  rw [hcomb, inv_two_mul_I, show exp ((a + 1) * w) = exp ((a - 1) * w) * exp (2 * w) by
    rw [← exp_add]; congr 1; ring]
  ring_nf; simp only [I_sq]; ring

/-- Stieltjes integral representation of `genTrigAuxF` for `a.re < 1` and `0 < z.re`. -/
theorem genTrigAuxF_eq_stieltjes_integral {a z : ℂ} (ha : a.re < 1) (hz : 0 < z.re) :
    genTrigAuxF a z = z ^ (a + 1) / Complex.Gamma (1 - a) *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a) * Real.exp (-s) / ((s : ℂ) ^ 2 + z ^ 2) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne re hz.ne'
  rw [genTrigAuxF_of_ne_zero a hz0, genTrigAuxFSheet_eq_stieltjes_integral ha
      (log_im z ▸ abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)),
    show exp ((a + 1) * log z) = z ^ (a + 1) from (by rw [mul_comm, cpow_def_of_ne_zero hz0]),
    show exp (2 * log z) = z ^ 2 from (by rw [two_mul, exp_add, exp_log hz0, sq])]

/-- Stieltjes integral representation of `genTrigAuxGSheet` for `a.re < 2` and
`|w.im| < π / 2`. -/
theorem genTrigAuxGSheet_eq_stieltjes_integral {a w : ℂ} (ha : a.re < 2)
    (hw : |w.im| < Real.pi / 2) :
    genTrigAuxGSheet a w = Complex.exp (a * w) / Complex.Gamma (1 - a) *
      ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (1 - a) * Real.exp (-s) / ((s : ℂ) ^ 2 + Complex.exp (2 * w)) := by
  by_cases ha1 : a = 1
  · subst ha1; simp [sub_self, Gamma_zero]
  · have h1a : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
    have hG := genTrigAuxGSheet_add_one (a - 1) w
    rw [sub_add_cancel, genTrigAuxFSheet_eq_stieltjes_integral
        (by rw [sub_re, one_re]; linarith) hw,
      show (a - 1) + 1 = a by ring, show -(a - 1) = 1 - a by ring,
      show (1 : ℂ) - (a - 1) = (1 - a) + 1 by ring, Gamma_add_one _ h1a] at hG
    rw [hG, ← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ h1a]

/-- Stieltjes integral representation of `genTrigAuxG` for `a.re < 2` and `0 < z.re`. -/
theorem genTrigAuxG_eq_stieltjes_integral {a z : ℂ} (ha : a.re < 2) (hz : 0 < z.re) :
    genTrigAuxG a z = z ^ a / Complex.Gamma (1 - a) *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (1 - a) * Real.exp (-s) / ((s : ℂ) ^ 2 + z ^ 2) := by
  have hz0 : z ≠ 0 := ne_of_apply_ne re hz.ne'
  rw [genTrigAuxG_of_ne_zero a hz0, genTrigAuxGSheet_eq_stieltjes_integral ha
      (log_im z ▸ abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)),
    show exp (a * log z) = z ^ a from (by rw [mul_comm, cpow_def_of_ne_zero hz0]),
    show exp (2 * log z) = z ^ 2 from (by rw [two_mul, exp_add, exp_log hz0, sq])]

private lemma integrableOn_rpow_mul_exp_neg_div_sq_add {p R : ℝ} (hp : 0 < p + 1) (hR : 0 < R) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-s) / (s ^ 2 + R ^ 2)) (Ioi 0) := by
  have h0 : IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-s)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl).congr_fun
      (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
  refine (h0.const_mul (R ^ 2)⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm (R ^ 2)⁻¹]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (sq_pos_of_pos hR) (le_add_of_nonneg_left (sq_nonneg s))) (by positivity)

private lemma real_stieltjes_integral_pos {p x : ℝ} (hp : 0 < p + 1) (hx : 0 < x) :
    0 < ∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-s) / (s ^ 2 + x ^ 2) := by
  have hf_cont : ContinuousOn (fun s : ℝ ↦ s ^ p * Real.exp (-s) / (s ^ 2 + x ^ 2)) (Ioi 0) :=
    ((continuousOn_of_forall_continuousAt fun s (hs : 0 < s) ↦
      Real.continuousAt_rpow_const s p (Or.inl hs.ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).div
      ((continuous_pow 2).add continuous_const).continuousOn
      fun s _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_pos hx)).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun _ (hs : 0 < _) ↦ by positivity))
    (integrableOn_rpow_mul_exp_neg_div_sq_add hp hx)]
  exact (IsOpen.measure_pos volume (hf_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi)
    ⟨1, zero_lt_one, div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_one p) (Real.exp_pos (-1)))
      (by positivity)⟩).trans_le (measure_mono fun _ ⟨ht0, hft⟩ ↦ ⟨ne_of_gt hft, ht0⟩)

private lemma real_stieltjes_mul_re_pos {e a p x : ℝ} (ha : a < 1) (hp : 0 < p + 1) (hx : 0 < x) :
    0 < ((x : ℂ) ^ (e : ℂ) / Gamma (((1 - a : ℝ) : ℂ)) * ∫ s in Ioi (0 : ℝ),
      (s : ℂ) ^ (p : ℂ) * (Real.exp (-s) : ℂ) / ((s : ℂ) ^ 2 + (x : ℂ) ^ 2)).re := by
  have hint : ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p : ℂ) * (Real.exp (-s) : ℂ) /
      ((s : ℂ) ^ 2 + (x : ℂ) ^ 2) =
      ((∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-s) / (s ^ 2 + x ^ 2) : ℝ) : ℂ) :=
    (setIntegral_congr_fun (g := fun s : ℝ ↦ ((s ^ p * Real.exp (-s) / (s ^ 2 + x ^ 2) : ℝ) : ℂ))
      measurableSet_Ioi fun s (hs : 0 < s) ↦ by rw [← ofReal_cpow hs.le]; push_cast; rfl).trans
      (by simpa only [ofRealCLM_apply] using
        ofRealCLM.integral_comp_comm (integrableOn_rpow_mul_exp_neg_div_sq_add hp hx))
  rw [hint, Gamma_ofReal, ← ofReal_cpow hx.le, ← ofReal_div, ← ofReal_mul, ofReal_re]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos (sub_pos.2 ha)))
    (real_stieltjes_integral_pos hp hx)

/-- Positivity of `genTrigAuxF a x` for real `a < 1` and `x > 0`. -/
theorem genTrigAuxF_pos {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (genTrigAuxF (a : ℂ) (x : ℂ)).re ∧ (genTrigAuxF (a : ℂ) (x : ℂ)).im = 0 := by
  refine ⟨?_, genTrigAuxF_im_eq_zero a hx.le⟩
  rw [genTrigAuxF_eq_stieltjes_integral (by simpa using ha) (by simpa using hx),
    ← ofReal_one, ← ofReal_add, ← ofReal_sub, ← ofReal_neg]
  exact real_stieltjes_mul_re_pos ha (by linarith) hx

/-- Positivity of `genTrigAuxG a x` for real `a < 1` and `x > 0`. -/
theorem genTrigAuxG_pos {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (genTrigAuxG (a : ℂ) (x : ℂ)).re ∧ (genTrigAuxG (a : ℂ) (x : ℂ)).im = 0 := by
  refine ⟨?_, genTrigAuxG_im_eq_zero a hx.le⟩
  rw [genTrigAuxG_eq_stieltjes_integral (by simpa using ha.trans (by norm_num))
    (by simpa using hx), ← ofReal_one, ← ofReal_sub]
  exact real_stieltjes_mul_re_pos ha (by linarith) hx

private lemma norm_integral_cpow_mul_exp_neg_div_sq_add_le {p : ℂ} (hp : 0 < p.re + 1)
    {R : ℝ} (hR : 0 < R) :
    ‖∫ s in Ioi (0 : ℝ), (s : ℂ) ^ p * (Real.exp (-s) : ℂ) / ((s : ℂ) ^ 2 + (R : ℂ) ^ 2)‖ ≤
      Real.Gamma (p.re + 1) / R ^ 2 := by
  have hint_re : IntegrableOn (fun s : ℝ ↦ s ^ p.re * Real.exp (-s)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl).congr_fun
      (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right]) measurableSet_Ioi
  have hle : ∀ s ∈ Ioi (0 : ℝ),
      ‖(s : ℂ) ^ p * (Real.exp (-s) : ℂ) / ((s : ℂ) ^ 2 + (R : ℂ) ^ 2)‖ ≤
        s ^ p.re * Real.exp (-s) / R ^ 2 := fun s (hs : 0 < s) ↦ by
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      show (s : ℂ) ^ 2 + (R : ℂ) ^ 2 = ((s ^ 2 + R ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR) (by linarith [sq_nonneg s])
  have hg := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp zero_lt_one
  simp only [Real.one_rpow, one_mul, add_sub_cancel_right] at hg
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((hint_re.div_const (R ^ 2)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun s hs ↦ by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hle s hs))
    (hint_re.div_const (R ^ 2)) measurableSet_Ioi hle).trans_eq (by rw [integral_div, hg]))

private lemma tendsto_stieltjes_aux_atTop {F : ℝ → ℂ} {e p d : ℂ} (hp : 0 < p.re + 1)
    (he : e.re < 2)
    (hF : ∀ R : ℝ, 0 < R → F R = (R : ℂ) ^ e / Gamma d *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ p * (Real.exp (-s) : ℂ) / ((s : ℂ) ^ 2 + (R : ℂ) ^ 2)) :
    Tendsto F atTop (𝓝 0) := by
  let C : ℝ := Real.Gamma (p.re + 1) / ‖Gamma d‖
  have hlim : Tendsto (fun R : ℝ ↦ C * R ^ (e.re - 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.2 he)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [hF R hR, norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hR]
  calc R ^ e.re / ‖Gamma d‖ * ‖∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ p * (Real.exp (-s) : ℂ) / ((s : ℂ) ^ 2 + (R : ℂ) ^ 2)‖
      ≤ C * (R ^ e.re / R ^ 2) :=
        (mul_le_mul_of_nonneg_left (norm_integral_cpow_mul_exp_neg_div_sq_add_le hp hR)
          (by positivity)).trans_eq (by dsimp only [C]; ring)
    _ = C * R ^ (e.re - 2) := by rw [← Real.rpow_two R, ← Real.rpow_sub hR]

/-- Decay of `genTrigAuxF a R` as `R → +∞` when `a.re < 1`. -/
theorem tendsto_genTrigAuxF_atTop {a : ℂ} (ha : a.re < 1) :
    Tendsto (fun R : ℝ ↦ genTrigAuxF a (R : ℂ)) atTop (𝓝 0) :=
  tendsto_stieltjes_aux_atTop (e := a + 1) (p := -a) (d := 1 - a)
    (by rw [neg_re]; linarith) (by rw [add_re, one_re]; linarith)
    fun _ hR ↦ genTrigAuxF_eq_stieltjes_integral ha (by simpa using hR)

/-- Decay of `genTrigAuxG a R` as `R → +∞` when `a.re < 2`. -/
theorem tendsto_genTrigAuxG_atTop {a : ℂ} (ha : a.re < 2) :
    Tendsto (fun R : ℝ ↦ genTrigAuxG a (R : ℂ)) atTop (𝓝 0) :=
  tendsto_stieltjes_aux_atTop (e := a) (p := 1 - a) (d := 1 - a)
    (by rw [sub_re, one_re]; linarith) ha
    fun _ hR ↦ genTrigAuxG_eq_stieltjes_integral ha (by simpa using hR)

private lemma tendsto_trig_comb_atTop {a : ℂ} (ha : a.re < 1) {F : ℝ → ℂ}
    (hb : ∀ R : ℝ, 0 < R → ‖F R‖ ≤ ‖genTrigAuxF a (R : ℂ)‖ + ‖genTrigAuxG a (R : ℂ)‖) :
    Tendsto F atTop (𝓝 0) :=
  squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ hb R hR) (by
    simpa only [norm_zero, add_zero] using (tendsto_genTrigAuxF_atTop ha).norm.add
      (tendsto_genTrigAuxG_atTop (ha.trans (by norm_num))).norm)

/-- Decay of `genSinIntegral a R` as `R → +∞` when `a.re < 1`. -/
theorem tendsto_genSinIntegral_atTop {a : ℂ} (ha : a.re < 1) :
    Tendsto (fun R : ℝ ↦ genSinIntegral a (R : ℂ)) atTop (𝓝 0) :=
  tendsto_trig_comb_atTop ha fun R hR ↦ by
    rw [genSinIntegral_eq_genTrigAuxF_cos_add_genTrigAuxG_sin a (ofReal_ne_zero.2 hR.ne')]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      simpa [norm_mul, ← ofReal_cos, ← ofReal_sin, norm_real] using
        mul_le_of_le_one_right (norm_nonneg _) (by first | exact Real.abs_cos_le_one R |
          exact Real.abs_sin_le_one R)

/-- Decay of `genCosIntegral a R` as `R → +∞` when `a.re < 1`. -/
theorem tendsto_genCosIntegral_atTop {a : ℂ} (ha : a.re < 1) :
    Tendsto (fun R : ℝ ↦ genCosIntegral a (R : ℂ)) atTop (𝓝 0) :=
  tendsto_trig_comb_atTop ha fun R hR ↦ by
    rw [genCosIntegral_eq_neg_genTrigAuxF_sin_add_genTrigAuxG_cos a (ofReal_ne_zero.2 hR.ne')]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      simpa [norm_mul, norm_neg, ← ofReal_cos, ← ofReal_sin, norm_real] using
        mul_le_of_le_one_right (norm_nonneg _) (by first | exact Real.abs_sin_le_one R |
          exact Real.abs_cos_le_one R)

private lemma tendsto_integral_cpow_mul_trig_eq {a : ℂ} {F trig : ℂ → ℂ} {x : ℝ} (hx : 0 < x)
    (htrig : Continuous trig)
    (hderiv : ∀ z ∈ slitPlane, HasDerivAt F (-(z ^ (a - 1) * trig z)) z)
    (htend : Tendsto (fun R : ℝ ↦ F (R : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, (t : ℂ) ^ (a - 1) * trig t) atTop (𝓝 (F (x : ℂ))) := by
  have hev : (fun R : ℝ ↦ ∫ t in x..R, (t : ℂ) ^ (a - 1) * trig t) =ᶠ[atTop]
      fun R : ℝ ↦ F (x : ℂ) - F (R : ℂ) := by
    filter_upwards [eventually_ge_atTop x] with R hR
    have hd : ∀ t ∈ uIcc x R, HasDerivAt (fun u : ℝ ↦ F (u : ℂ))
        (-((t : ℂ) ^ (a - 1) * trig (t : ℂ))) t := fun t ht ↦
      (hderiv (t : ℂ) (ofReal_mem_slitPlane.2 (hx.trans_le (uIcc_of_le hR ▸ ht).1))).comp_ofReal
    have hcont : ContinuousOn (fun t : ℝ ↦ -((t : ℂ) ^ (a - 1) * trig (t : ℂ))) (Icc x R) :=
      ContinuousOn.neg (((continuous_ofReal.continuousOn (s := Icc x R)).cpow_const fun _ ht ↦
        Or.inl (by simpa using hx.trans_le ht.1)).mul (htrig.comp continuous_ofReal).continuousOn)
    simpa only [intervalIntegral.integral_neg, neg_sub, neg_neg] using congrArg Neg.neg
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hR))
  simpa only [sub_zero] using (tendsto_const_nhds.sub htend).congr' hev.symm

/-- Improper oscillatory sine integral representation of `genSinIntegral` for `a.re < 1` and
`x > 0`. -/
theorem tendsto_integral_cpow_mul_sin_eq_genSinIntegral {a : ℂ} (ha : a.re < 1) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, (t : ℂ) ^ (a - 1) * Complex.sin t) atTop
      (𝓝 (genSinIntegral a (x : ℂ))) :=
  tendsto_integral_cpow_mul_trig_eq hx continuous_sin (fun _ hz ↦ hasDerivAt_genSinIntegral hz)
    (tendsto_genSinIntegral_atTop ha)

/-- Improper oscillatory cosine integral representation of `genCosIntegral` for `a.re < 1` and
`x > 0`. -/
theorem tendsto_integral_cpow_mul_cos_eq_genCosIntegral {a : ℂ} (ha : a.re < 1) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ∫ t in x..R, (t : ℂ) ^ (a - 1) * Complex.cos t) atTop
      (𝓝 (genCosIntegral a (x : ℂ))) :=
  tendsto_integral_cpow_mul_trig_eq hx continuous_cos (fun _ hz ↦ hasDerivAt_genCosIntegral hz)
    (tendsto_genCosIntegral_atTop ha)

/-! ### Classical special-function bridges -/

private lemma eq_of_hasDerivAt_eq_of_tendsto_Ioi {f g : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u ↦ f u - g u) 0 t)
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) : f x = g x := by
  have hev : (fun _ : ℝ ↦ f x - g x) =ᶠ[atTop] fun R ↦ f R - g R :=
    (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ isOpen_Ioi.is_const_of_deriv_eq_zero
      isPreconnected_Ioi (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) hx hR
  exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
    (by simpa only [sub_zero] using hf.sub hg))

/-- Bridge to the sine integral `Si(x) = ∫_0^x sinc t dt`: for `x > 0`,
`genSinIntegral 0 x = π / 2 - ∫ t in 0..x, Real.sinc t`. -/
theorem genSinIntegral_zero_left_ofReal {x : ℝ} (hx : 0 < x) :
    genSinIntegral 0 (x : ℂ) = ((Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.sinc t : ℝ) : ℂ) := by
  refine eq_of_hasDerivAt_eq_of_tendsto_Ioi (f := fun u : ℝ ↦ genSinIntegral 0 (u : ℂ))
    (g := fun u : ℝ ↦ ((Real.pi / 2 - ∫ t in (0 : ℝ)..u, Real.sinc t : ℝ) : ℂ)) hx
    (fun t (ht : 0 < t) ↦ ?_) (tendsto_genSinIntegral_atTop (by norm_num : (0 : ℂ).re < 1)) (by
      simpa only [Function.comp_def, sub_self, ofReal_zero] using (continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := Real.pi / 2)).sub TauCeti.Contour.tendsto_integral_sinc_atTop))
  refine (((hasDerivAt_genSinIntegral (ofReal_mem_slitPlane.2 ht)).comp_ofReal).fun_sub
    (by simpa only [Real.sinc_of_ne_zero ht.ne', ofReal_neg] using
      (((Real.continuous_sinc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub
        (Real.pi / 2)).ofReal_comp)).congr_deriv ?_
  rw [zero_sub, cpow_neg_one, ofReal_div, ofReal_sin]; ring

/-- Bridge to `Real.cosineIntegral`: for `x > 0`, `genCosIntegral 0 x = -Ci(x)`. -/
theorem genCosIntegral_zero_left_ofReal {x : ℝ} (hx : 0 < x) :
    genCosIntegral 0 (x : ℂ) = ((-Real.cosineIntegral x : ℝ) : ℂ) := by
  refine eq_of_hasDerivAt_eq_of_tendsto_Ioi (f := fun u : ℝ ↦ genCosIntegral 0 (u : ℂ))
    (g := fun u : ℝ ↦ ((-Real.cosineIntegral u : ℝ) : ℂ)) hx
    (fun t (ht : 0 < t) ↦ ?_) (tendsto_genCosIntegral_atTop (by norm_num : (0 : ℂ).re < 1)) (by
      simpa only [Function.comp_def, neg_zero, ofReal_zero] using
        (continuous_ofReal.tendsto _).comp Real.tendsto_cosineIntegral_atTop.neg)
  refine (((hasDerivAt_genCosIntegral (ofReal_mem_slitPlane.2 ht)).comp_ofReal).fun_sub
    (by simpa only [ofReal_neg] using
      (Real.hasDerivAt_cosineIntegral ht.ne').ofReal_comp.fun_neg)).congr_deriv ?_
  rw [zero_sub, cpow_neg_one, ofReal_div, ofReal_cos]; ring

private lemma log_pi_div_two_add_two_log {x : ℝ} (hx : 0 < x) :
    (Real.log (Real.pi / 2) : ℂ) + 2 * (Real.log x : ℂ) =
      log ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  calc (Real.log (Real.pi / 2) : ℂ) + 2 * (Real.log x : ℂ)
      = ((Real.log (Real.pi / 2) + Real.log (x ^ 2) : ℝ) : ℂ) := by
          rw [Real.log_pow]; push_cast; ring
    _ = log ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) := by
          rw [← Real.log_mul hpi2.ne' (sq_pos_of_pos hx).ne', ofReal_log (by positivity)]

/-- Complex Fresnel sheet identity connecting `genCosIntegralSheet (1 / 2)` and
`genSinIntegralSheet (1 / 2)` to `Complex.erf`. -/
theorem half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf (w₀ : ℂ) :
    (1 / 2 - genCosIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
        (Real.sqrt (2 * Real.pi) : ℂ)) +
      Complex.I *
        (1 / 2 - genSinIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
          (Real.sqrt (2 * Real.pi) : ℂ)) =
      (1 + Complex.I) / 2 *
        Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀) := by
  let k : ℂ := (Real.sqrt Real.pi / 2 : ℂ) * (1 - I)
  let w : ℂ → ℂ := fun u ↦ (Real.log (Real.pi / 2) : ℂ) + 2 * u
  let F : ℂ → ℂ := fun u ↦
    (1 / 2 - genCosIntegralSheet (1 / 2) (w u) / (Real.sqrt (2 * Real.pi) : ℂ)) +
      I * (1 / 2 - genSinIntegralSheet (1 / 2) (w u) / (Real.sqrt (2 * Real.pi) : ℂ)) -
      (1 + I) / 2 * erf (k * exp u)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsqrt_rel : (Real.sqrt (Real.pi / 2) : ℂ) * 2 / (Real.sqrt (2 * Real.pi) : ℂ) = 1 := by
    have hsr : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show (2 * Real.pi : ℝ) = 2 ^ 2 * (Real.pi / 2) by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq two_pos.le]
    rw [hsr]; push_cast; field_simp [ofReal_ne_zero.2 (Real.sqrt_pos.2 hpi2).ne']
  have hk_sq : -k ^ 2 = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    dsimp only [k]; rw [mul_pow, div_pow, hsq, sub_sq, one_pow, mul_one, I_sq]; push_cast; ring
  have hk_coeff : (1 + I) / 2 * (2 / Real.sqrt Real.pi : ℂ) * k = 1 := by
    dsimp only [k]; field_simp [ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne']
    ring_nf; simp [I_sq]; ring
  have hF_deriv : ∀ u : ℂ, HasDerivAt F 0 u := fun u ↦ by
    have hw_deriv : HasDerivAt w 2 u := by
      dsimp only [w]
      simpa only [mul_one] using
        ((hasDerivAt_id' u).const_mul (2 : ℂ)).const_add (Real.log (Real.pi / 2) : ℂ)
    have hexp_half : exp ((1 / 2 : ℂ) * w u) = (Real.sqrt (Real.pi / 2) : ℂ) * exp u := by
      rw [show (1 / 2 : ℂ) * w u = ((Real.log (Real.pi / 2) * (1 / 2) : ℝ) : ℂ) + u by
          dsimp only [w]; push_cast; ring,
        exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hpi2, ← Real.sqrt_eq_rpow]
    have hL : HasDerivAt (fun v : ℂ ↦
        (1 / 2 - genCosIntegralSheet (1 / 2) (w v) / (Real.sqrt (2 * Real.pi) : ℂ)) +
          I * (1 / 2 - genSinIntegralSheet (1 / 2) (w v) / (Real.sqrt (2 * Real.pi) : ℂ)))
        (exp u * exp (exp (w u) * I)) u := by
      refine (((((hasDerivAt_genCosIntegralSheet (1 / 2) (w u)).comp u hw_deriv).div_const
        _).const_sub _).fun_add (((((hasDerivAt_genSinIntegralSheet (1 / 2) (w u)).comp u
        hw_deriv).div_const _).const_sub _).const_mul I)).congr_deriv ?_
      rw [hexp_half, exp_mul_I]
      linear_combination (exp u * (cos (exp (w u)) + sin (exp (w u)) * I)) * hsqrt_rel
    have hR : HasDerivAt (fun v : ℂ ↦ (1 + I) / 2 * erf (k * exp v))
        (exp u * exp (exp (w u) * I)) u := by
      refine (((hasDerivAt_erf (k * exp u)).comp u ((hasDerivAt_exp u).const_mul k)).const_mul
        ((1 + I) / 2)).congr_deriv ?_
      have hexp_w : exp (w u) = ((Real.pi / 2 : ℝ) : ℂ) * exp (2 * u) := by
        dsimp only [w]; rw [exp_add, ← ofReal_exp, Real.exp_log hpi2]
      rw [show -(k * exp u) ^ 2 = exp (w u) * I by
        rw [show -(k * exp u) ^ 2 = (-k ^ 2) * exp u ^ 2 by ring, hk_sq, ← exp_natCast_mul,
          Nat.cast_ofNat, hexp_w]; ring]
      linear_combination (exp u * exp (exp (w u) * I)) * hk_coeff
    dsimp only [F]; simpa only [sub_self] using hL.fun_sub hR
  have hconst : ∀ R : ℝ, F w₀ = F (Real.log R : ℂ) := fun R ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
      (fun u ↦ (hF_deriv u).deriv) w₀ (Real.log R : ℂ)
  have hlim : Tendsto (fun R : ℝ ↦ F (Real.log R : ℂ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun R : ℝ ↦ Real.pi / 2 * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hpi2
    have hfr : Tendsto (fun R : ℝ ↦ (Real.fresnelC R : ℂ) + I * (Real.fresnelS R : ℂ)) atTop
        (𝓝 ((1 / 2 : ℂ) + I * (1 / 2 : ℂ))) := by
      simpa only [Function.comp_def, ofReal_div, ofReal_one, ofReal_ofNat] using
        ((continuous_ofReal.tendsto _).comp Real.tendsto_fresnelC_atTop).add
          (((continuous_ofReal.tendsto _).comp Real.tendsto_fresnelS_atTop).const_mul I)
    have hev : (fun R : ℝ ↦ F (Real.log R : ℂ)) =ᶠ[atTop] fun R : ℝ ↦
        ((1 / 2 : ℂ) - genCosIntegral (1 / 2) ((Real.pi / 2 * R ^ 2 : ℝ) : ℂ) /
          (Real.sqrt (2 * Real.pi) : ℂ)) + I * ((1 / 2 : ℂ) - genSinIntegral (1 / 2)
            ((Real.pi / 2 * R ^ 2 : ℝ) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) -
          ((Real.fresnelC R : ℂ) + I * (Real.fresnelS R : ℂ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hne : ((Real.pi / 2 * R ^ 2 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (mul_pos hpi2 (sq_pos_of_pos hR)).ne'
      dsimp only [F, w]
      rw [log_pi_div_two_add_two_log hR, ← genCosIntegral_of_ne_zero (1 / 2) hne,
        ← genSinIntegral_of_ne_zero (1 / 2) hne, ← ofReal_exp, Real.exp_log hR,
        ← Real.fresnelC_add_im_fresnelS_eq_erf R]
    simpa only [Function.comp_def, zero_div, sub_zero, sub_self] using
      (((tendsto_const_nhds.sub (((tendsto_genCosIntegral_atTop (by norm_num :
          (1 / 2 : ℂ).re < 1)).comp harg).div_const (Real.sqrt (2 * Real.pi) : ℂ))).add
        ((tendsto_const_nhds.sub (((tendsto_genSinIntegral_atTop (by norm_num :
          (1 / 2 : ℂ).re < 1)).comp harg).div_const
          (Real.sqrt (2 * Real.pi) : ℂ))).const_mul I)).sub hfr).congr' hev.symm
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun R ↦ (hconst R).symm))

private lemma fresnel_bridge_ofReal {x : ℝ} (hx : 0 < x) :
    ((1 / 2 - (genCosIntegral (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ)).re /
        Real.sqrt (2 * Real.pi) : ℝ) : ℂ) +
      I * ((1 / 2 - (genSinIntegral (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ)).re /
        Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (Real.fresnelC x : ℂ) + I * (Real.fresnelS x : ℂ) := by
  have heq := half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf (Real.log x : ℂ)
  have hne : ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos (by positivity) (sq_pos_of_pos hx)).ne'
  have hre : ∀ F : ℂ → ℂ → ℂ, (∀ a : ℝ, ∀ {y : ℝ}, 0 ≤ y → (F (a : ℂ) (y : ℂ)).im = 0) →
      F (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ) =
        ((F (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ)).re : ℂ) := fun F him ↦ by
    have h0 := (conj_eq_iff_re.1 (conj_eq_iff_im.2
      (him (1 / 2 : ℝ) (y := Real.pi / 2 * x ^ 2) (by positivity)))).symm
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul, ofReal_pow] using h0
  rw [log_pi_div_two_add_two_log hx, ← genCosIntegral_of_ne_zero (1 / 2) hne,
    ← genSinIntegral_of_ne_zero (1 / 2) hne, ← ofReal_exp, Real.exp_log hx,
    ← Real.fresnelC_add_im_fresnelS_eq_erf x, hre _ (fun a {y} hy ↦ genCosIntegral_im_eq_zero a hy),
    hre _ (fun a {y} hy ↦ genSinIntegral_im_eq_zero a hy)] at heq
  simpa only [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat] using heq

/-- Bridge to `Real.fresnelS` for `x > 0`. -/
theorem fresnelS_eq_genSinIntegral {x : ℝ} (hx : 0 < x) : Real.fresnelS x =
    1 / 2 - (genSinIntegral (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ)).re /
      Real.sqrt (2 * Real.pi) := by
  simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, mul_zero,
    add_zero, zero_add] using (congrArg im (fresnel_bridge_ofReal hx)).symm

/-- Bridge to `Real.fresnelC` for `x > 0`. -/
theorem fresnelC_eq_genCosIntegral {x : ℝ} (hx : 0 < x) : Real.fresnelC x =
    1 / 2 - (genCosIntegral (1 / 2) ((Real.pi / 2 * x ^ 2 : ℝ) : ℂ)).re /
      Real.sqrt (2 * Real.pi) := by
  simpa only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, mul_zero,
    sub_zero, add_zero] using (congrArg re (fresnel_bridge_ofReal hx)).symm

private lemma erf_conj (z : ℂ) : erf (starRingEnd ℂ z) = starRingEnd ℂ (erf z) := by
  rw [erf_def, erf_def, show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by
    push_cast; rfl, map_mul, conj_ofReal, conj_tsum]
  congr 2; ext n; simp [map_div₀, map_mul, map_pow, map_ofNat]

private lemma half_sub_genCosIntegralSheet_sub_I_mul_genSinIntegralSheet_eq_erf (w₀ : ℂ) :
    (1 / 2 - genCosIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
        (Real.sqrt (2 * Real.pi) : ℂ)) - Complex.I * (1 / 2 - genSinIntegralSheet (1 / 2)
          ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) / (Real.sqrt (2 * Real.pi) : ℂ)) =
      (1 - Complex.I) / 2 *
        Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * Complex.exp w₀) := by
  have heq := congrArg (starRingEnd ℂ)
    (half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf (starRingEnd ℂ w₀))
  have hc := genCosIntegralSheet_conj (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀)
  have hs := genSinIntegralSheet_conj (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀)
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat] ] at hc hs
  simp only [map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I] at heq
  rw [← erf_conj] at heq
  simp only [map_mul, map_div₀, map_ofNat, conj_ofReal, map_sub, map_one, conj_I,
    ← exp_conj, starRingEnd_self_apply] at heq
  rw [show (Real.log (Real.pi / 2) : ℂ) + 2 * starRingEnd ℂ w₀ =
      starRingEnd ℂ ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) by
      rw [map_add, map_mul, map_ofNat, conj_ofReal], hc, hs, starRingEnd_self_apply,
    starRingEnd_self_apply] at heq
  simpa only [sub_eq_add_neg, neg_mul, neg_neg] using heq

/-- Complex `Complex.erf` sheet identity for `genSinIntegralSheet (1 / 2)`. -/
theorem half_sub_genSinIntegralSheet_half_eq_erf (w₀ : ℂ) :
    1 / 2 - genSinIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
        (Real.sqrt (2 * Real.pi) : ℂ) =
      (1 - Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀) +
        (1 + Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * Complex.exp w₀) := by
  have hp := half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf w₀
  have hm := half_sub_genCosIntegralSheet_sub_I_mul_genSinIntegralSheet_eq_erf w₀
  have hsub := congrArg (fun z : ℂ ↦ -(I / 2) * z) (congrArg₂ (· - ·) hp hm)
  set S : ℂ := 1 / 2 - genSinIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
    (Real.sqrt (2 * Real.pi) : ℂ)
  set C : ℂ := 1 / 2 - genCosIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
    (Real.sqrt (2 * Real.pi) : ℂ)
  calc S = -(I / 2) * ((C + I * S) - (C - I * S)) := by ring_nf; simp only [I_sq]; ring
    _ = _ := hsub.trans (by ring_nf; simp only [I_sq]; ring)

/-- Complex `Complex.erf` sheet identity for `genCosIntegralSheet (1 / 2)`. -/
theorem half_sub_genCosIntegralSheet_half_eq_erf (w₀ : ℂ) :
    1 / 2 - genCosIntegralSheet (1 / 2) ((Real.log (Real.pi / 2) : ℂ) + 2 * w₀) /
        (Real.sqrt (2 * Real.pi) : ℂ) =
      (1 + Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * Complex.exp w₀) +
        (1 - Complex.I) / 4 *
          Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * Complex.exp w₀) := by
  have hp := half_sub_genCosIntegralSheet_add_I_mul_genSinIntegralSheet_eq_erf w₀
  have hm := half_sub_genCosIntegralSheet_sub_I_mul_genSinIntegralSheet_eq_erf w₀
  linear_combination (1 / 2 : ℂ) * congrArg₂ (· + ·) hp hm

end Complex

end
