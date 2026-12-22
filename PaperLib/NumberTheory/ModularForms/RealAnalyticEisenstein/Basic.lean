module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Iwasawa Decomposition and Montoro's Real-Analytic Eisenstein Series

This module develops the 2D Iwasawa decomposition on $\mathrm{GL}_2^+(\mathbb{R})$, the parabolic
coset identification $\Gamma^\infty_+ \backslash \mathrm{SL}_2(\mathbb{Z}) \simeq
\mathrm{gammaSet}\; 1\; 1\; 0$, Montoro's real-analytic character functions $f_{q, s_1, s_2}$,
and the real-analytic Eisenstein series $E.f_q$ and $E^\sharp.f_q = \zeta(s_1 - s_2 + 1)\, E.f_q$.

## Main declarations

- `ModularForm.iwasawaScale`, `ModularForm.iwasawaY`, `ModularForm.iwasawaX`,
  `ModularForm.iwasawaRotFactor`, `ModularForm.upperTri`, `ModularForm.exists_iwasawa_eq`,
  `ModularForm.iwasawa_unique`: 2D Iwasawa coordinates and unique 3-factor decomposition on
  `GL(2, ℝ)⁺`.
- `ModularForm.gammaInftySL`, `ModularForm.gammaInftyCosets`,
  `ModularForm.gammaInftyCosetEquivGammaSet`: parabolic subgroup $\Gamma^\infty_+ = \langle T
  \rangle$ and bijection $\Gamma^\infty_+ \backslash \mathrm{SL}_2(\mathbb{Z}) \simeq
  \mathrm{gammaSet}\; 1\; 1\; 0$.
- `ModularForm.realAnalyticChar`, `ModularForm.realAnalyticCharQuot`,
  `ModularForm.realAnalyticEisenstein`, `ModularForm.sharpRealAnalyticEisenstein`,
  `ModularForm.realAnalyticEisensteinOne`, `ModularForm.sharpRealAnalyticEisensteinOne`:
  Montoro's character functions, real-analytic Eisenstein series, single-variable slice, absolute
  convergence on $\mathrm{Re}((s_1 - s_2 + 1)/2) > 1$, lattice-sum identity, rotation
  equivariance, $\mathrm{SL}_2(\mathbb{Z})$ invariance, odd-$q$ vanishing, and $4 \nmid q$ vanishing
  at $g = I$.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real

namespace ModularForm

/-! ### 1. 2D Iwasawa Decomposition on `GL(2, ℝ)⁺` -/

/-- Positive scale factor `u = √(det g)` in the 2D Iwasawa decomposition of `g : GL(2, ℝ)⁺`. -/
def iwasawaScale (g : GL(2, ℝ)⁺) : ℝ :=
  Real.sqrt g.val.det

/-- Definitional equation for `ModularForm.iwasawaScale`. -/
theorem iwasawaScale_def (g : GL(2, ℝ)⁺) : iwasawaScale g = Real.sqrt g.val.det := rfl

/-- The Iwasawa scale factor `iwasawaScale g` is strictly positive. -/
theorem iwasawaScale_pos (g : GL(2, ℝ)⁺) : 0 < iwasawaScale g :=
  Real.sqrt_pos.mpr g.prop

/-- Squaring `iwasawaScale g` recovers `det g`. -/
theorem iwasawaScale_sq (g : GL(2, ℝ)⁺) : iwasawaScale g ^ 2 = g.val.det :=
  Real.sq_sqrt g.prop.le

@[simp]
theorem iwasawaScale_one : iwasawaScale 1 = 1 := by simp [iwasawaScale]

@[simp]
theorem iwasawaScale_neg (g : GL(2, ℝ)⁺) : iwasawaScale (-g) = iwasawaScale g := by
  simp [iwasawaScale, GeneralLinearGroup.val_det_apply, Matrix.det_neg]

/-- Upper half-plane ordinate `y = Im(g • i)` in the 2D Iwasawa decomposition of `g`. -/
def iwasawaY (g : GL(2, ℝ)⁺) : ℝ :=
  (g • UpperHalfPlane.I).im

/-- Definitional equation for `ModularForm.iwasawaY`. -/
theorem iwasawaY_def (g : GL(2, ℝ)⁺) : iwasawaY g = (g • UpperHalfPlane.I).im := rfl

/-- The Iwasawa ordinate `iwasawaY g` is strictly positive. -/
theorem iwasawaY_pos (g : GL(2, ℝ)⁺) : 0 < iwasawaY g :=
  (g • UpperHalfPlane.I).im_pos

/-- Upper half-plane abscissa `x = Re(g • i)` in the 2D Iwasawa decomposition of `g`. -/
def iwasawaX (g : GL(2, ℝ)⁺) : ℝ :=
  (g • UpperHalfPlane.I).re

/-- Definitional equation for `ModularForm.iwasawaX`. -/
theorem iwasawaX_def (g : GL(2, ℝ)⁺) : iwasawaX g = (g • UpperHalfPlane.I).re := rfl

private lemma bottom_row_sq_pos (g : GL(2, ℝ)⁺) :
    0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  have hne : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 ∨
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    have hdet : (g.val.det : ℝ) = 0 := by
      rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [h.1, h.2]
    exact g.prop.ne' hdet
  rcases hne with hc | hd
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)

/-- Formula `iwasawaY g = det g / (c² + d²)` in terms of the bottom row `(c, d)` of `g`. -/
theorem iwasawaY_eq_det_div (g : GL(2, ℝ)⁺) :
    iwasawaY g = g.val.det /
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
  have hpos : (0 : ℝ) < g.val.det := g.prop
  have h1 : iwasawaY g = (g.val • UpperHalfPlane.I).im := rfl
  rw [h1, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hpos, UpperHalfPlane.I_im, mul_one]
  congr 1
  simp only [UpperHalfPlane.denom, UpperHalfPlane.coe_I, Complex.normSq_apply,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add,
    Complex.add_im, Complex.mul_im, add_zero]
  ring

/-- Formula `iwasawaX g = (a c + b d) / (c² + d²)` in terms of the entries of `g`. -/
theorem iwasawaX_eq (g : GL(2, ℝ)⁺) :
    iwasawaX g =
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 *
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
  have h1 : iwasawaX g = (g.val • UpperHalfPlane.I).re := rfl
  rw [h1, UpperHalfPlane.re_smul, UpperHalfPlane.num, UpperHalfPlane.denom, Complex.div_re]
  simp only [UpperHalfPlane.coe_I, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add,
    Complex.add_im, Complex.mul_im, add_zero, Complex.normSq_apply]
  change _ = _
  ring

@[simp]
theorem iwasawaY_one : iwasawaY 1 = 1 := by simp [iwasawaY]

@[simp]
theorem iwasawaX_one : iwasawaX 1 = 0 := by simp [iwasawaX]

@[simp]
theorem iwasawaY_neg (g : GL(2, ℝ)⁺) : iwasawaY (-g) = iwasawaY g := by
  simp [iwasawaY, Subgroup.smul_def]

@[simp]
theorem iwasawaX_neg (g : GL(2, ℝ)⁺) : iwasawaX (-g) = iwasawaX g := by
  simp [iwasawaX, Subgroup.smul_def]

/-- Unitary `SO(2)` rotation factor `e^{iθ} = (d - i c) / √(c² + d²)` of `g : GL(2, ℝ)⁺`. -/
def iwasawaRotFactor (g : GL(2, ℝ)⁺) : ℂ :=
  ((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
      Complex.I * (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)) /
    (Real.sqrt
      (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) : ℂ)

/-- Definitional equation for `ModularForm.iwasawaRotFactor`. -/
theorem iwasawaRotFactor_def (g : GL(2, ℝ)⁺) :
    iwasawaRotFactor g =
      ((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
          Complex.I * (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)) /
        (Real.sqrt
          (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
            ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) : ℂ) := rfl

/-- The Iwasawa rotation factor lies on the unit circle. -/
theorem norm_iwasawaRotFactor (g : GL(2, ℝ)⁺) : ‖iwasawaRotFactor g‖ = 1 := by
  have hpos : 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := bottom_row_sq_pos g
  have hsqrt : 0 < Real.sqrt (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := Real.sqrt_pos.mpr hpos
  rw [iwasawaRotFactor_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  have hnum : ‖(((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
      Complex.I * (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)‖ =
      Real.sqrt (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq, add_comm]
  rw [hnum, div_self hsqrt.ne']

/-- The Iwasawa rotation factor is nonzero. -/
theorem iwasawaRotFactor_ne_zero (g : GL(2, ℝ)⁺) : iwasawaRotFactor g ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_iwasawaRotFactor]; exact one_ne_zero)

@[simp]
theorem iwasawaRotFactor_one : iwasawaRotFactor 1 = 1 := by simp [iwasawaRotFactor]

@[simp]
theorem iwasawaRotFactor_neg (g : GL(2, ℝ)⁺) : iwasawaRotFactor (-g) = -iwasawaRotFactor g := by
  simp only [iwasawaRotFactor, GLPos.coe_neg_apply, Complex.ofReal_neg, mul_neg, neg_sq]
  ring

@[simp]
theorem iwasawaRotFactor_rotation (φ : ℝ) :
    iwasawaRotFactor (↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) =
      Complex.exp (φ * Complex.I) := by
  have h10 : ((↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) :
      GL (Fin 2) ℝ).val 1 0 = -Real.sin φ := by simp [Matrix.SpecialLinearGroup.coe_rotation]
  have h11 : ((↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) :
      GL (Fin 2) ℝ).val 1 1 = Real.cos φ := by simp [Matrix.SpecialLinearGroup.coe_rotation]
  rw [iwasawaRotFactor_def, h10, h11]
  have hsq : (-Real.sin φ) ^ 2 + Real.cos φ ^ 2 = 1 := by rw [neg_sq, Real.sin_sq_add_cos_sq]
  rw [hsq, Real.sqrt_one, Complex.ofReal_one, div_one, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Right multiplication by `rotation φ` multiplies `iwasawaRotFactor` by `exp (φ * I)`. -/
theorem iwasawaRotFactor_mul_rotation (g : GL(2, ℝ)⁺) (φ : ℝ) :
    iwasawaRotFactor (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) =
      Complex.exp (φ * Complex.I) * iwasawaRotFactor g := by
  set c := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have h10 : ((g * ↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) :
      GL (Fin 2) ℝ).val 1 0 = c * Real.cos φ - d * Real.sin φ := by
    simp [c, d, Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h11 : ((g * ↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) :
      GL (Fin 2) ℝ).val 1 1 = c * Real.sin φ + d * Real.cos φ := by
    simp [c, d, Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : (c * Real.cos φ - d * Real.sin φ) ^ 2 +
      (c * Real.sin φ + d * Real.cos φ) ^ 2 = c ^ 2 + d ^ 2 := by
    linear_combination (c ^ 2 + d ^ 2) * Real.cos_sq_add_sin_sq φ
  rw [iwasawaRotFactor_def, h10, h11, hsq, iwasawaRotFactor_def, Complex.exp_mul_I,
    mul_div_assoc']
  congr 1
  simp only [c, d, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring_nf
  simp only [Complex.I_sq]
  ring

@[simp]
theorem iwasawaScale_mul_rotation (g : GL(2, ℝ)⁺) (φ : ℝ) :
    iwasawaScale (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) = iwasawaScale g := by
  simp [iwasawaScale, map_mul]

private lemma rotation_smul_I (φ : ℝ) :
    (↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) • UpperHalfPlane.I =
      UpperHalfPlane.I := by
  ext
  rw [Subgroup.smul_def, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom,
    SpecialLinearGroup.coe_GLPos_coe_GL_coe_matrix, SpecialLinearGroup.coe_rotation,
    UpperHalfPlane.coe_I, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hdenom : ((-Real.sin φ : ℝ) : ℂ) * Complex.I + ((Real.cos φ : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hnsq := congrArg Complex.normSq h0
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add,
      Complex.add_im, Complex.mul_im, add_zero, Complex.zero_re, Complex.zero_im] at hnsq
    have hsc := Real.sin_sq_add_cos_sq φ
    linarith [show (-Real.sin φ) * (-Real.sin φ) + Real.cos φ * Real.cos φ =
      Real.sin φ ^ 2 + Real.cos φ ^ 2 by ring]
  rw [div_eq_iff hdenom]
  simp only [Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

@[simp]
theorem iwasawaY_mul_rotation (g : GL(2, ℝ)⁺) (φ : ℝ) :
    iwasawaY (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) = iwasawaY g := by
  rw [iwasawaY, mul_smul, rotation_smul_I]
  rfl

@[simp]
theorem iwasawaX_mul_rotation (g : GL(2, ℝ)⁺) (φ : ℝ) :
    iwasawaX (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) = iwasawaX g := by
  rw [iwasawaX, mul_smul, rotation_smul_I]
  rfl

/-- Upper-triangular parabolic-diagonal matrix `[√y, x / √y; 0, 1 / √y]` of determinant `1`
(for `y > 0`). -/
def upperTri (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.sqrt y else x / Real.sqrt y)
    else (if j = 0 then 0 else 1 / Real.sqrt y)

@[simp] theorem upperTri_apply_zero_zero (x y : ℝ) : upperTri x y 0 0 = Real.sqrt y := rfl

@[simp] theorem upperTri_apply_zero_one (x y : ℝ) : upperTri x y 0 1 = x / Real.sqrt y := rfl

@[simp] theorem upperTri_apply_one_zero (x y : ℝ) : upperTri x y 1 0 = 0 := rfl

@[simp] theorem upperTri_apply_one_one (x y : ℝ) : upperTri x y 1 1 = 1 / Real.sqrt y := rfl

/-- The determinant of `upperTri x y` is `1` when `0 < y`. -/
theorem det_upperTri {y : ℝ} (hy : 0 < y) (x : ℝ) : (upperTri x y).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hy)]

private lemma iwasawaProd_00 (u x y θ : ℝ) :
    ((u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 =
      u * Real.sqrt y * Real.cos θ - (u * x / Real.sqrt y) * Real.sin θ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_rotation,
    -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

private lemma iwasawaProd_01 (u x y θ : ℝ) :
    ((u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
      u * Real.sqrt y * Real.sin θ + (u * x / Real.sqrt y) * Real.cos θ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_rotation,
    -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

private lemma iwasawaProd_10 (u x y θ : ℝ) :
    ((u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 =
      -(u / Real.sqrt y) * Real.sin θ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_rotation,
    -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

private lemma iwasawaProd_11 (u x y θ : ℝ) :
    ((u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 =
      (u / Real.sqrt y) * Real.cos θ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_rotation,
    -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

/-- Existence of the 2D Iwasawa decomposition `g = (u • 1) * upperTri x y * rotation θ`. -/
theorem exists_iwasawa_eq (g : GL(2, ℝ)⁺) :
    ∃ (u x y θ : ℝ), 0 < u ∧ 0 < y ∧ θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
          (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) := by
  set w := iwasawaRotFactor g
  have hw : ‖w‖ = 1 := norm_iwasawaRotFactor g
  have harg := Complex.norm_mul_exp_arg_mul_I w
  rw [hw] at harg
  simp only [Complex.ofReal_one, one_mul] at harg
  set θ₀ := Complex.arg w
  have hlt : -Real.pi < θ₀ := Complex.neg_pi_lt_arg w
  have hle : θ₀ ≤ Real.pi := Complex.arg_le_pi w
  set θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp [θ]
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hexp : Complex.exp (θ * Complex.I) = w := by
    dsimp [θ]
    split_ifs with h
    · exact harg
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
      exact harg
  have hcos : Real.cos θ = w.re := by
    have := congrArg Complex.re hexp
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
  have hsin : Real.sin θ = w.im := by
    have := congrArg Complex.im hexp
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
  set u := iwasawaScale g
  set x := iwasawaX g
  set y := iwasawaY g
  refine ⟨u, x, y, θ, iwasawaScale_pos g, iwasawaY_pos g, hθ_mem, ?_⟩
  set a := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hden : 0 < c ^ 2 + d ^ 2 := bottom_row_sq_pos g
  have hr : 0 < Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hden
  have hr2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hden.le
  have hdet : a * d - b * c = (g.val.det : ℝ) := by
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hy_eq : y = (g.val.det : ℝ) / (c ^ 2 + d ^ 2) := iwasawaY_eq_det_div g
  have hx_eq : x = (a * c + b * d) / (c ^ 2 + d ^ 2) := iwasawaX_eq g
  have hu2 : u ^ 2 = (g.val.det : ℝ) := iwasawaScale_sq g
  have hu0 : u ≠ 0 := (iwasawaScale_pos g).ne'
  have h_eq : a * d - b * c = u ^ 2 := by linarith [hdet, hu2]
  have hsqy : Real.sqrt y = u / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [hy_eq, Real.sqrt_div g.prop.le]
    rfl
  have hwre : w.re = d / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [show w = (d - Complex.I * c) / (Real.sqrt (c ^ 2 + d ^ 2) : ℂ) from rfl,
      Complex.div_re, Complex.normSq_ofReal]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
      one_mul, zero_sub, zero_div, add_zero]
    rw [← hr2]
    field_simp [hr.ne']
  have hwim : w.im = -c / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [show w = (d - Complex.I * c) / (Real.sqrt (c ^ 2 + d ^ 2) : ℂ) from rfl,
      Complex.div_im, Complex.normSq_ofReal]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im,
      one_mul, zero_sub, zero_div, sub_zero]
    rw [← hr2]
    field_simp [hr.ne']
    ring
  have hcos' : Real.cos θ = d / Real.sqrt (c ^ 2 + d ^ 2) := hcos.trans hwre
  have hsin' : Real.sin θ = -c / Real.sqrt (c ^ 2 + d ^ 2) := hsin.trans hwim
  apply Matrix.ext
  intro i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · change a = _
    rw [iwasawaProd_00, hsqy, hx_eq, hcos', hsin']
    field_simp [hr.ne', hden.ne', hu0]
    rw [hr2]
    linear_combination (c ^ 2 + d ^ 2) * d * h_eq
  · change b = _
    rw [iwasawaProd_01, hsqy, hx_eq, hcos', hsin']
    field_simp [hr.ne', hden.ne', hu0]
    rw [hr2]
    linear_combination -(c ^ 2 + d ^ 2) * c * h_eq
  · change c = _
    rw [iwasawaProd_10, hsqy, hsin']
    field_simp [hr.ne', hu0]
  · change d = _
    rw [iwasawaProd_11, hsqy, hcos']
    field_simp [hr.ne', hu0]

/-- Uniqueness of the 2D Iwasawa parameters `(u, x, y, θ)` relative to the canonical invariants. -/
theorem iwasawa_unique (g : GL(2, ℝ)⁺) {u x y θ : ℝ}
    (hu : 0 < u) (hy : 0 < y) (_hθ : θ ∈ Set.Ico 0 (2 * Real.pi))
    (hg : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x y *
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) :
    u = iwasawaScale g ∧ x = iwasawaX g ∧ y = iwasawaY g ∧
      Complex.exp (θ * Complex.I) = iwasawaRotFactor g := by
  have hdet_mat : (g.val.det : ℝ) = u ^ 2 := by
    rw [GeneralLinearGroup.val_det_apply, hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin, mul_one, det_upperTri hy x,
      (Matrix.SpecialLinearGroup.rotation θ).det_coe, mul_one, mul_one]
  have hu_eq : u = iwasawaScale g := by rw [iwasawaScale_def, hdet_mat, Real.sqrt_sq hu.le]
  have hc : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      -(u / Real.sqrt y) * Real.sin θ := by rw [hg, iwasawaProd_10]
  have hd : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (u / Real.sqrt y) * Real.cos θ := by rw [hg, iwasawaProd_11]
  have ha : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      u * Real.sqrt y * Real.cos θ - (u * x / Real.sqrt y) * Real.sin θ := by
    rw [hg, iwasawaProd_00]
  have hb : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      u * Real.sqrt y * Real.sin θ + (u * x / Real.sqrt y) * Real.cos θ := by
    rw [hg, iwasawaProd_01]
  have hcd_sq : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = u ^ 2 / y := by
    rw [hc, hd]
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    calc (-(u / Real.sqrt y) * Real.sin θ) ^ 2 + (u / Real.sqrt y * Real.cos θ) ^ 2
        = (u ^ 2 / Real.sqrt y ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = u ^ 2 / y := by rw [hsy, Real.sin_sq_add_cos_sq, mul_one]
  have hy_eq : y = iwasawaY g := by
    rw [iwasawaY_eq_det_div, hdet_mat, hcd_sq]
    field_simp
  have hsqrt_cd : Real.sqrt (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) = u / Real.sqrt y := by
    rw [hcd_sq, Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu.le]
  have hrot : Complex.exp (θ * Complex.I) = iwasawaRotFactor g := by
    rw [iwasawaRotFactor_def, hsqrt_cd, hd, hc, Complex.exp_mul_I]
    have hur : ((u / Real.sqrt y : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hu (Real.sqrt_pos.mpr hy)).ne'
    rw [eq_div_iff hur]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hx_eq : x = iwasawaX g := by
    rw [iwasawaX_eq, hcd_sq, ha, hb, hc, hd]
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hy0 : y ≠ 0 := hy.ne'
    have hu0 : u ≠ 0 := hu.ne'
    have hsy0 : Real.sqrt y ≠ 0 := Real.sqrt_ne_zero'.mpr hy
    have hnum : (u * Real.sqrt y * Real.cos θ - u * x / Real.sqrt y * Real.sin θ) *
        (-(u / Real.sqrt y) * Real.sin θ) +
        (u * Real.sqrt y * Real.sin θ + u * x / Real.sqrt y * Real.cos θ) *
        (u / Real.sqrt y * Real.cos θ) = x * (u ^ 2 / y) := by
      have h1 : (u * Real.sqrt y * Real.cos θ - u * x / Real.sqrt y * Real.sin θ) *
          (-(u / Real.sqrt y) * Real.sin θ) +
          (u * Real.sqrt y * Real.sin θ + u * x / Real.sqrt y * Real.cos θ) *
          (u / Real.sqrt y * Real.cos θ) =
          (u ^ 2 * x / Real.sqrt y ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        field_simp
        ring
      rw [h1, hsy, Real.sin_sq_add_cos_sq, mul_one]
      ring
    rw [hnum]
    field_simp
  exact ⟨hu_eq, hx_eq, hy_eq, hrot⟩

/-- Uniqueness of the 2D Iwasawa parameters `(u, x, y, θ)` between two decompositions. -/
theorem iwasawa_unique_eq (g : GL(2, ℝ)⁺) {u₁ x₁ y₁ θ₁ u₂ x₂ y₂ θ₂ : ℝ}
    (hu₁ : 0 < u₁) (hy₁ : 0 < y₁) (hθ₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (hg₁ : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (u₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x₁ y₁ *
        (Matrix.SpecialLinearGroup.rotation θ₁ : Matrix (Fin 2) (Fin 2) ℝ))
    (hu₂ : 0 < u₂) (hy₂ : 0 < y₂) (hθ₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi))
    (hg₂ : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (u₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * upperTri x₂ y₂ *
        (Matrix.SpecialLinearGroup.rotation θ₂ : Matrix (Fin 2) (Fin 2) ℝ)) :
    u₁ = u₂ ∧ x₁ = x₂ ∧ y₁ = y₂ ∧ θ₁ = θ₂ := by
  obtain ⟨rfl, rfl, rfl, he₁⟩ := iwasawa_unique g hu₁ hy₁ hθ₁ hg₁
  obtain ⟨rfl, rfl, rfl, he₂⟩ := iwasawa_unique g hu₂ hy₂ hθ₂ hg₂
  refine ⟨rfl, rfl, rfl, ?_⟩
  have he : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := he₁.trans he₂.symm
  rw [Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  have hreal : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have him : ((θ₁ : ℂ) * Complex.I).im = θ₁ := by simp
    have him2 : ((θ₂ : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I)).im =
        θ₂ + k * (2 * Real.pi) := by simp [mul_assoc]
    have him_eq := congrArg Complex.im hk
    rw [him, him2] at him_eq
    exact him_eq
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hk_neg | hk_pos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith [hθ₁.1, hθ₂.2]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hmul : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith [hθ₁.2, hθ₂.1]
  subst hk0
  simpa using hreal

/-! ### 2. Parabolic Subgroup `Γ^∞₊` and Coset Equivalence `Γ^∞₊ \ SL(2, ℤ) ≃ gammaSet 1 1 0` -/

/-- The positive parabolic subgroup `Γ^∞₊ = ⟨T⟩ ≤ SL(2, ℤ)`. -/
def gammaInftySL : Subgroup SL(2, ℤ) :=
  Subgroup.zpowers ModularGroup.T

theorem mem_gammaInftySL_iff (γ : SL(2, ℤ)) :
    γ ∈ gammaInftySL ↔ ∃ n : ℤ, ModularGroup.T ^ n = γ :=
  Subgroup.mem_zpowers_iff

theorem gammaInftySL_mul_apply_one {γ : SL(2, ℤ)} (hγ : γ ∈ gammaInftySL)
    (g : GL(2, ℝ)⁺) (j : Fin 2) :
    (((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g : GL(2, ℝ)⁺) :
      GL (Fin 2) ℝ).val 1 j = ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j := by
  obtain ⟨n, rfl⟩ := (mem_gammaInftySL_iff γ).mp hγ
  have hrow10 : (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have hrow11 : (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  simp only [Subgroup.coe_mul, GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    SpecialLinearGroup.coe_GLPos_coe_GL_coe_matrix, SpecialLinearGroup.coe_matrix_coe,
    Matrix.map_apply, Int.coe_castRingHom]
  rw [hrow10, hrow11]
  simp

/-- `iwasawaScale` is left-invariant under `Γ^∞₊`. -/
@[simp]
theorem iwasawaScale_mul_left_gammaInfty {γ : SL(2, ℤ)} (_hγ : γ ∈ gammaInftySL)
    (g : GL(2, ℝ)⁺) :
    iwasawaScale ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) = iwasawaScale g := by
  simp [iwasawaScale, map_mul]

/-- `iwasawaY` is left-invariant under `Γ^∞₊`. -/
@[simp]
theorem iwasawaY_mul_left_gammaInfty {γ : SL(2, ℤ)} (hγ : γ ∈ gammaInftySL)
    (g : GL(2, ℝ)⁺) :
    iwasawaY ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) = iwasawaY g := by
  rw [iwasawaY_eq_det_div, iwasawaY_eq_det_div]
  have hdet : (((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g).val.det : ℝ) = g.val.det := by simp [map_mul]
  rw [hdet, gammaInftySL_mul_apply_one hγ g 0, gammaInftySL_mul_apply_one hγ g 1]

/-- `iwasawaRotFactor` is left-invariant under `Γ^∞₊`. -/
@[simp]
theorem iwasawaRotFactor_mul_left_gammaInfty {γ : SL(2, ℤ)} (hγ : γ ∈ gammaInftySL)
    (g : GL(2, ℝ)⁺) :
    iwasawaRotFactor ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) = iwasawaRotFactor g := by
  rw [iwasawaRotFactor_def, iwasawaRotFactor_def,
    gammaInftySL_mul_apply_one hγ g 0, gammaInftySL_mul_apply_one hγ g 1]

/-- Right coset space `Γ^∞₊ \ SL(2, ℤ)` via the left-multiplication orbit relation. -/
abbrev gammaInftyCosets : Type :=
  Quotient (MulAction.orbitRel gammaInftySL SL(2, ℤ))

/-- Two matrices in `SL(2, ℤ)` lie in the same `Γ^∞₊`-orbit iff their bottom rows agree. -/
theorem orbitRel_gammaInftySL_iff (γ₁ γ₂ : SL(2, ℤ)) :
    (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ₁ γ₂ ↔
      γ₁ 1 0 = γ₂ 1 0 ∧ γ₁ 1 1 = γ₂ 1 1 := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, hmul⟩
    obtain ⟨n, hn⟩ := (mem_gammaInftySL_iff h).mp hh
    have h1 : h * γ₂ = γ₁ := hmul
    rw [← h1, ← hn]
    have hrow10 : (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
    have hrow11 : (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
    constructor <;>
    · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hrow10, hrow11]
      simp
  · rintro ⟨h10, h11⟩
    set h : SL(2, ℤ) := γ₁ * γ₂⁻¹
    have h0 : h 1 0 = 0 := by
      simp only [h, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        SpecialLinearGroup.inv_apply_zero_zero, SpecialLinearGroup.inv_apply_one_zero]
      rw [h10, h11]
      ring
    have h1 : h 1 1 = 1 := by
      simp only [h, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        SpecialLinearGroup.inv_apply_zero_one, SpecialLinearGroup.inv_apply_one_one]
      rw [h10, h11]
      have hdet := SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ₂
      linarith
    have h00 : h 0 0 = 1 := by
      have hdet := SpecialLinearGroup.fin_two_mul_sub_mul_eq_one h
      rw [h0, h1] at hdet
      linarith
    have hT : ModularGroup.T ^ (h 0 1) = h := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, h0, h1]
    exact ⟨⟨h, (mem_gammaInftySL_iff h).mpr ⟨h 0 1, hT⟩⟩, show h * γ₂ = γ₁ by simp [h]⟩

/-- Canonical bijection `Γ^∞₊ \ SL(2, ℤ) ≃ gammaSet 1 1 0` sending `[γ]` to `![γ 1 0, γ 1 1]`. -/
def gammaInftyCosetEquivGammaSet :
    gammaInftyCosets ≃ _root_.EisensteinSeries.gammaSet 1 1 0 where
  toFun := Quotient.lift (s := MulAction.orbitRel gammaInftySL SL(2, ℤ))
    (fun γ : SL(2, ℤ) ↦
      (⟨![γ 1 0, γ 1 1], by
        rw [_root_.EisensteinSeries.mem_gammaSet_one]
        exact SpecialLinearGroup.isCoprime_row γ 1⟩ : _root_.EisensteinSeries.gammaSet 1 1 0))
    (fun γ₁ γ₂ h ↦ by
      change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ₁ γ₂ at h
      obtain ⟨h10, h11⟩ := (orbitRel_gammaInftySL_iff γ₁ γ₂).mp h
      exact Subtype.ext (by ext i; fin_cases i <;> simp [h10, h11]))
  invFun v :=
    Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ))
      (Classical.choose
        (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1))
  left_inv c := by
    refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
    refine Quotient.sound (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) ?_
    change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) _ γ
    rw [orbitRel_gammaInftySL_iff]
    exact Classical.choose_spec
      (((_root_.EisensteinSeries.mem_gammaSet_one ![γ 1 0, γ 1 1]).mp
        (by rw [_root_.EisensteinSeries.mem_gammaSet_one]
            exact SpecialLinearGroup.isCoprime_row γ 1)).exists_SL2_row 1)
  right_inv v := by
    ext i
    have hspec := Classical.choose_spec
      (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
    fin_cases i <;> simp [hspec.1, hspec.2]

@[simp]
theorem gammaInftyCosetEquivGammaSet_mk (γ : SL(2, ℤ)) :
    (gammaInftyCosetEquivGammaSet
      (Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ)).val = ![γ 1 0, γ 1 1] := rfl

theorem gammaInftyCosetEquivGammaSet_symm_iff (v : _root_.EisensteinSeries.gammaSet 1 1 0)
    (γ : SL(2, ℤ)) :
    gammaInftyCosetEquivGammaSet.symm v =
        Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ ↔
      γ 1 0 = v.val 0 ∧ γ 1 1 = v.val 1 := by
  have hspec := Classical.choose_spec
    (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
  constructor
  · intro h
    have h' := Quotient.exact (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) h
    change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) _ γ at h'
    rw [orbitRel_gammaInftySL_iff] at h'
    exact ⟨h'.1.symm.trans hspec.1, h'.2.symm.trans hspec.2⟩
  · intro h
    refine Quotient.sound (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) ?_
    change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) _ γ
    rw [orbitRel_gammaInftySL_iff]
    exact ⟨hspec.1.trans h.1.symm, hspec.2.trans h.2.symm⟩

/-- Right multiplication on `Γ^∞₊ \ SL(2, ℤ)` by `σ : SL(2, ℤ)`. -/
def gammaInftyCosetMulRight (c : gammaInftyCosets) (σ : SL(2, ℤ)) : gammaInftyCosets :=
  Quotient.liftOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c
    (fun γ ↦ Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) (γ * σ))
    (fun γ₁ γ₂ h ↦ Quotient.sound (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) <| by
      change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ₁ γ₂ at h
      change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) (γ₁ * σ) (γ₂ * σ)
      rw [orbitRel_gammaInftySL_iff] at h ⊢
      constructor <;>
      · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h.1, h.2])

@[simp]
theorem gammaInftyCosetMulRight_mk (γ σ : SL(2, ℤ)) :
    gammaInftyCosetMulRight
      (Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ) σ =
      Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) (γ * σ) := rfl

@[simp]
theorem gammaInftyCosetMulRight_one (c : gammaInftyCosets) :
    gammaInftyCosetMulRight c 1 = c :=
  Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ by simp

theorem gammaInftyCosetMulRight_mul (c : gammaInftyCosets) (σ₁ σ₂ : SL(2, ℤ)) :
    gammaInftyCosetMulRight (gammaInftyCosetMulRight c σ₁) σ₂ =
      gammaInftyCosetMulRight c (σ₁ * σ₂) :=
  Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ by
    simp [mul_assoc]

/-- Right multiplication by `σ : SL(2, ℤ)` as an equivalence on `Γ^∞₊ \ SL(2, ℤ)`. -/
def gammaInftyCosetMulRightEquiv (σ : SL(2, ℤ)) : gammaInftyCosets ≃ gammaInftyCosets where
  toFun c := gammaInftyCosetMulRight c σ
  invFun c := gammaInftyCosetMulRight c σ⁻¹
  left_inv c := by
    dsimp
    rw [gammaInftyCosetMulRight_mul, mul_inv_cancel, gammaInftyCosetMulRight_one]
  right_inv c := by
    dsimp
    rw [gammaInftyCosetMulRight_mul, inv_mul_cancel, gammaInftyCosetMulRight_one]

theorem gammaInftyCosetEquivGammaSet_mulRight (c : gammaInftyCosets) (σ : SL(2, ℤ)) :
    (gammaInftyCosetEquivGammaSet (gammaInftyCosetMulRight c σ)).val =
      (gammaInftyCosetEquivGammaSet c).val ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, SpecialLinearGroup.coe_mul,
    Matrix.mul_apply]

/-! ### 3. Montoro Character Functions `realAnalyticChar` -/

/-- Montoro's character function `f_{q, s₁, s₂}(g) = u^{s₁+s₂} y^{(s₁-s₂+1)/2} e^{i q θ}`
on `g : GL(2, ℝ)⁺`. -/
def realAnalyticChar (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) : ℂ :=
  (iwasawaScale g : ℂ) ^ (s₁ + s₂) * (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) *
    (iwasawaRotFactor g) ^ q

/-- Definitional equation for `ModularForm.realAnalyticChar`. -/
theorem realAnalyticChar_def (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    realAnalyticChar q s₁ s₂ g =
      (iwasawaScale g : ℂ) ^ (s₁ + s₂) * (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) *
        (iwasawaRotFactor g) ^ q := rfl

/-- `realAnalyticChar` is left-invariant under `Γ^∞₊`. -/
theorem realAnalyticChar_mul_left_gammaInfty (q : ℤ) (s₁ s₂ : ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ gammaInftySL) (g : GL(2, ℝ)⁺) :
    realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) =
      realAnalyticChar q s₁ s₂ g := by
  simp [realAnalyticChar, hγ]

/-- Negating `g : GL(2, ℝ)⁺` multiplies `realAnalyticChar q s₁ s₂ g` by `(-1)^q`. -/
@[simp]
theorem realAnalyticChar_neg (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    realAnalyticChar q s₁ s₂ (-g) = (-1 : ℂ) ^ q * realAnalyticChar q s₁ s₂ g := by
  simp only [realAnalyticChar, iwasawaScale_neg, iwasawaY_neg, iwasawaRotFactor_neg]
  rw [neg_eq_neg_one_mul, mul_zpow]
  ring

/-- Right rotation equivariance of `realAnalyticChar`. -/
theorem realAnalyticChar_mul_rotation (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) (φ : ℝ) :
    realAnalyticChar q s₁ s₂ (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) =
      Complex.exp (q * φ * Complex.I) * realAnalyticChar q s₁ s₂ g := by
  simp only [realAnalyticChar, iwasawaScale_mul_rotation, iwasawaY_mul_rotation,
    iwasawaRotFactor_mul_rotation, mul_zpow]
  rw [← exp_intCast_mul, mul_assoc (q : ℂ) (φ : ℂ) Complex.I]
  ring

/-- Descent of `realAnalyticChar q s₁ s₂ (↑γ * g)` to the coset space `Γ^∞₊ \ SL(2, ℤ)`. -/
def realAnalyticCharQuot (q : ℤ) (s₁ s₂ : ℂ) (c : gammaInftyCosets) (g : GL(2, ℝ)⁺) : ℂ :=
  Quotient.liftOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c
    (fun γ ↦ realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g))
    (fun γ₁ γ₂ h ↦ by
      change (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ₁ γ₂ at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨⟨k, hk⟩, hmul⟩ := h
      have h1 : k * γ₂ = γ₁ := hmul
      rw [← h1]
      have hcast : (↑((k * γ₂ : SL(2, ℤ)) : SL(2, ℝ)) : GL(2, ℝ)⁺) =
          (↑(k : SL(2, ℝ)) : GL(2, ℝ)⁺) * (↑(γ₂ : SL(2, ℝ)) : GL(2, ℝ)⁺) := by
        simp [map_mul]
      rw [hcast, mul_assoc, realAnalyticChar_mul_left_gammaInfty q s₁ s₂ hk])

@[simp]
theorem realAnalyticCharQuot_mk (q : ℤ) (s₁ s₂ : ℂ) (γ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    realAnalyticCharQuot q s₁ s₂
        (Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ) g =
      realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) := rfl

theorem realAnalyticCharQuot_mulRight (q : ℤ) (s₁ s₂ : ℂ) (c : gammaInftyCosets)
    (σ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetMulRight c σ) g =
      realAnalyticCharQuot q s₁ s₂ c ((↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) := by
  refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
  have hcast : (↑((γ * σ : SL(2, ℤ)) : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * (↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) := by
    simp [map_mul]
  rw [gammaInftyCosetMulRight_mk, realAnalyticCharQuot_mk, realAnalyticCharQuot_mk,
    hcast, mul_assoc]

theorem realAnalyticCharQuot_mul_rotation (q : ℤ) (s₁ s₂ : ℂ) (c : gammaInftyCosets)
    (g : GL(2, ℝ)⁺) (φ : ℝ) :
    realAnalyticCharQuot q s₁ s₂ c (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) =
      Complex.exp (q * φ * Complex.I) * realAnalyticCharQuot q s₁ s₂ c g := by
  refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
  rw [realAnalyticCharQuot_mk, realAnalyticCharQuot_mk, ← mul_assoc,
    realAnalyticChar_mul_rotation]

private lemma ofReal_cpow_two_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ w = (r : ℂ) ^ (2 * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (sq_pos_of_pos hr).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'),
    ← Complex.ofReal_log (sq_pos_of_pos hr).le, ← Complex.ofReal_log hr.le,
    Real.log_pow, Nat.cast_ofNat]
  congr 1
  push_cast
  ring

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ (-w) := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow ha.le, Complex.ofReal_inv]
  have hb_arg : (b : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hb.le]
    exact Real.pi_pos.ne
  rw [Complex.inv_cpow _ _ hb_arg, Complex.cpow_neg]

/-- Explicit evaluation of `realAnalyticChar q s₁ s₂` on `γ : SL(2, ℤ)`. -/
theorem realAnalyticChar_SL (q : ℤ) (s₁ s₂ : ℂ) (γ : SL(2, ℤ)) :
    realAnalyticChar q s₁ s₂ (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      ((γ 1 0 : ℂ) ^ 2 + (γ 1 1 : ℂ) ^ 2) ^ (-((s₁ - s₂ + 1) / 2)) * (-Complex.I) ^ q *
        ((((γ 1 0 : ℂ) + Complex.I * (γ 1 1 : ℂ)) /
          (Real.sqrt ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) : ℂ)) ^ q) := by
  set g : GL(2, ℝ)⁺ := (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺)
  have h10 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (γ 1 0 : ℝ) := by simp [g]
  have h11 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (γ 1 1 : ℝ) := by simp [g]
  have hdet : (g.val.det : ℝ) = 1 := by simp [g]
  have hscale : iwasawaScale g = 1 := by simp [iwasawaScale_def, hdet]
  have hy : iwasawaY g = 1 / ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) := by
    rw [iwasawaY_eq_det_div, hdet, h10, h11]
  have hcd_pos : 0 < (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
    simpa [h10, h11] using bottom_row_sq_pos g
  have hy_cpow : (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) =
      ((γ 1 0 : ℂ) ^ 2 + (γ 1 1 : ℂ) ^ 2) ^ (-((s₁ - s₂ + 1) / 2)) := by
    rw [hy, ofReal_div_cpow one_pos hcd_pos, Complex.ofReal_one, Complex.one_cpow, one_mul]
    push_cast
    rfl
  have hrot : (iwasawaRotFactor g) ^ q = (-Complex.I) ^ q *
      ((((γ 1 0 : ℂ) + Complex.I * (γ 1 1 : ℂ)) /
        (Real.sqrt ((γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2) : ℂ)) ^ q) := by
    rw [← mul_zpow]
    congr 1
    rw [iwasawaRotFactor_def, h10, h11, mul_div_assoc']
    congr 1
    simp only [Complex.ofReal_intCast]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [realAnalyticChar_def, hscale, Complex.ofReal_one, Complex.one_cpow, one_mul,
    hy_cpow, hrot]
  ring

/-- Explicit formula for `realAnalyticChar q s₁ s₂ (↑γ * g)` in terms of `z = g • I` and
the bottom row `(m, n) = (γ 1 0, γ 1 1)`. -/
theorem realAnalyticChar_SL_mul (q : ℤ) (s₁ s₂ : ℂ) (γ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) =
      ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
        (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) * (iwasawaRotFactor g) ^ q *
        ((((γ 1 0 : ℂ) * star ((g • UpperHalfPlane.I : ℍ) : ℂ) + (γ 1 1 : ℂ)) /
          (‖(γ 1 0 : ℂ) * ((g • UpperHalfPlane.I : ℍ) : ℂ) + (γ 1 1 : ℂ)‖ : ℂ)) ^ q) *
        (‖(γ 1 0 : ℂ) * ((g • UpperHalfPlane.I : ℍ) : ℂ) + (γ 1 1 : ℂ)‖ : ℂ) ^
          (-(s₁ - s₂ + 1)) := by
  set γg : GL(2, ℝ)⁺ := (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g
  set a := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set m : ℝ := (γ 1 0 : ℝ)
  set n : ℝ := (γ 1 1 : ℝ)
  set z : ℍ := g • UpperHalfPlane.I
  set w : ℂ := (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)
  have hw_ne : w ≠ 0 := by
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      have hrow := SpecialLinearGroup.row_ne_zero γ 1
      by_contra h
      simp only [not_or, ne_eq, not_not] at h
      apply hrow
      ext j
      fin_cases j
      · exact Int.cast_eq_zero.mp h.1
      · exact Int.cast_eq_zero.mp h.2
    have hline : (fun i : Fin 2 ↦ if i = 0 then m else n) ≠ 0 := by
      intro h0
      rcases hmn with hm | hn
      · exact hm (by simpa using congrFun h0 0)
      · exact hn (by simpa using congrFun h0 1)
    simpa [w, m, n] using UpperHalfPlane.linear_ne_zero z hline
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have h10 : ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = m * a + n * c := by
    simp [γg, a, c, m, n, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = m * b + n * d := by
    simp [γg, b, d, m, n, Matrix.mul_apply, Fin.sum_univ_two]
  have hz_coe : (z : ℂ) = ((a : ℂ) * Complex.I + b) / ((c : ℂ) * Complex.I + d) := by
    change ((g.val • UpperHalfPlane.I : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos g.prop]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, a, b, c, d]
  have hdenom_ne : (c : ℂ) * Complex.I + d ≠ 0 := by
    simpa [UpperHalfPlane.denom, c, d] using UpperHalfPlane.denom_ne_zero g.val UpperHalfPlane.I
  have hstar_denom : (d : ℂ) - Complex.I * c ≠ 0 := by
    have h1 : star ((c : ℂ) * Complex.I + d) = (d : ℂ) - Complex.I * c := by
      simp [sub_eq_add_neg, add_comm, mul_comm]
    rw [← h1]
    exact star_ne_zero.mpr hdenom_ne
  have hstar_z : star (z : ℂ) = ((b : ℂ) - Complex.I * a) / ((d : ℂ) - Complex.I * c) := by
    rw [hz_coe, star_div₀]
    simp [sub_eq_add_neg, add_comm, mul_comm]
  have hstar_w : star w = (γ 1 0 : ℂ) * star (z : ℂ) + (γ 1 1 : ℂ) := by simp [w]
  have hlin_comb : (((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
      Complex.I * (((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) =
      ((d : ℂ) - Complex.I * c) * star w := by
    rw [h10, h11, hstar_w, hstar_z]
    field_simp [hstar_denom]
    simp only [m, n]
    push_cast
    ring
  have hcd_pos : 0 < c ^ 2 + d ^ 2 := bottom_row_sq_pos g
  have hnorm_cd : ‖(d : ℂ) - Complex.I * c‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq, add_comm]
  have hnorm_lin :
      Real.sqrt (((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) =
      Real.sqrt (c ^ 2 + d ^ 2) * ‖w‖ := by
    have hnorm_lhs : ‖(((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
        Complex.I * (((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)‖ =
        Real.sqrt (((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
          ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq, add_comm]
    rw [← hnorm_lhs, hlin_comb, norm_mul, hnorm_cd, norm_star]
  have hsq_lin : ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      ((γg : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 =
      (c ^ 2 + d ^ 2) * ‖w‖ ^ 2 := by
    have h1 := congrArg (· ^ 2) hnorm_lin
    rw [Real.sq_sqrt (bottom_row_sq_pos γg).le, mul_pow, Real.sq_sqrt hcd_pos.le] at h1
    exact h1
  have hdet_eq : (γg.val.det : ℝ) = g.val.det := by simp [γg, map_mul]
  have hscale_eq : iwasawaScale γg = iwasawaScale g := by simp [iwasawaScale_def, hdet_eq]
  have hscale_cpow : (iwasawaScale γg : ℂ) ^ (s₁ + s₂) =
      ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) := by
    rw [hscale_eq, ← iwasawaScale_sq g, ofReal_cpow_two_mul (iwasawaScale_pos g)]
    congr 1
    ring
  have hy_eq : iwasawaY γg = iwasawaY g / ‖w‖ ^ 2 := by
    rw [iwasawaY_eq_det_div, hdet_eq, hsq_lin, iwasawaY_eq_det_div]
    change (g.val.det : ℝ) / ((c ^ 2 + d ^ 2) * ‖w‖ ^ 2) =
      ((g.val.det : ℝ) / (c ^ 2 + d ^ 2)) / ‖w‖ ^ 2
    rw [div_div]
  have hy_cpow : (iwasawaY γg : ℂ) ^ ((s₁ - s₂ + 1) / 2) =
      (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) * (‖w‖ : ℂ) ^ (-(s₁ - s₂ + 1)) := by
    rw [hy_eq, ofReal_div_cpow (iwasawaY_pos g) (sq_pos_of_pos hw_norm_pos),
      ofReal_cpow_two_mul hw_norm_pos]
    congr 2
    ring
  have hrot_eq : iwasawaRotFactor γg =
      iwasawaRotFactor g * (star w / (‖w‖ : ℂ)) := by
    rw [iwasawaRotFactor_def, hlin_comb, hnorm_lin, iwasawaRotFactor_def, Complex.ofReal_mul]
    exact (div_mul_div_comm ((d : ℂ) - Complex.I * c) (Real.sqrt (c ^ 2 + d ^ 2) : ℂ)
      (star w) (‖w‖ : ℂ)).symm
  rw [realAnalyticChar_def, hscale_cpow, hy_cpow, hrot_eq, mul_zpow, hstar_w]
  dsimp only [w, z]
  ring

/-! ### 4. Real-Analytic Eisenstein Series, Lattice Sum, and Symmetries -/

/-- Montoro's real-analytic Eisenstein series `E.f_q(g, s₁, s₂)` summed over `Γ^∞₊ \ SL(2, ℤ)`. -/
def realAnalyticEisenstein (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) : ℂ :=
  ∑' c : gammaInftyCosets, realAnalyticCharQuot q s₁ s₂ c g

/-- Definitional equation for `ModularForm.realAnalyticEisenstein`. -/
theorem realAnalyticEisenstein_def (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    realAnalyticEisenstein q s₁ s₂ g =
      ∑' c : gammaInftyCosets, realAnalyticCharQuot q s₁ s₂ c g := rfl

/-- Zeta-completed real-analytic Eisenstein series `E^♯.f_q(g, s₁, s₂) = ζ(s₁-s₂+1) E.f_q`. -/
def sharpRealAnalyticEisenstein (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) : ℂ :=
  riemannZeta (s₁ - s₂ + 1) * realAnalyticEisenstein q s₁ s₂ g

/-- Definitional equation for `ModularForm.sharpRealAnalyticEisenstein`. -/
theorem sharpRealAnalyticEisenstein_def (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisenstein q s₁ s₂ g =
      riemannZeta (s₁ - s₂ + 1) * realAnalyticEisenstein q s₁ s₂ g := rfl

/-- Single-variable slice `s ↦ E.f_q(g, s - 1/2, -s + 1/2)` of `realAnalyticEisenstein`. -/
def realAnalyticEisensteinOne (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) : ℂ :=
  realAnalyticEisenstein q (s - 1 / 2) (-s + 1 / 2) g

/-- Definitional equation for `ModularForm.realAnalyticEisensteinOne`. -/
theorem realAnalyticEisensteinOne_def (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    realAnalyticEisensteinOne q g s = realAnalyticEisenstein q (s - 1 / 2) (-s + 1 / 2) g := rfl

/-- Single-variable slice `s ↦ E^♯.f_q(g, s - 1/2, -s + 1/2)` of `sharpRealAnalyticEisenstein`. -/
def sharpRealAnalyticEisensteinOne (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) : ℂ :=
  sharpRealAnalyticEisenstein q (s - 1 / 2) (-s + 1 / 2) g

/-- Definitional equation for `ModularForm.sharpRealAnalyticEisensteinOne`. -/
theorem sharpRealAnalyticEisensteinOne_def (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    sharpRealAnalyticEisensteinOne q g s =
      sharpRealAnalyticEisenstein q (s - 1 / 2) (-s + 1 / 2) g := rfl

private lemma tsum_mul_left_of_ne_zero {α : Type*} {c : ℂ} (hc : c ≠ 0) (f : α → ℂ) :
    ∑' x, c * f x = c * ∑' x, f x := by
  by_cases hf : Summable f
  · exact hf.tsum_mul_left c
  · have hcf : ¬ Summable (fun x ↦ c * f x) := by
      intro h
      apply hf
      simpa [hc] using h.mul_left c⁻¹
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hcf, mul_zero]

/-- Factoring the determinant weight `(det g)^((s₁+s₂)/2)` reduces `sharpRealAnalyticEisenstein`
to the single-variable slice `sharpRealAnalyticEisensteinOne`. -/
theorem sharpRealAnalyticEisenstein_eq_det_cpow_mul_one (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisenstein q s₁ s₂ g =
      ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
        sharpRealAnalyticEisensteinOne q g ((s₁ - s₂ + 1) / 2) := by
  set s := (s₁ - s₂ + 1) / 2
  have hs_eq : (s - 1 / 2) - (-s + 1 / 2) + 1 = s₁ - s₂ + 1 := by ring
  have hs_sum : (s - 1 / 2) + (-s + 1 / 2) = 0 := by ring
  have hs_half : ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = (s₁ - s₂ + 1) / 2 := by ring
  have hdet_ne : ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, _⟩
    exact g.prop.ne' (Complex.ofReal_eq_zero.mp h0)
  have hterm : ∀ c : gammaInftyCosets,
      realAnalyticCharQuot q s₁ s₂ c g =
        ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
          realAnalyticCharQuot q (s - 1 / 2) (-s + 1 / 2) c g := by
    intro c
    refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
    rw [realAnalyticCharQuot_mk, realAnalyticCharQuot_mk, realAnalyticChar_def,
      realAnalyticChar_def]
    have hsc : iwasawaScale ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) = iwasawaScale g := by
      simp [iwasawaScale_def, map_mul]
    rw [hsc, hs_sum, hs_half, Complex.cpow_zero, one_mul,
      ← iwasawaScale_sq g, ofReal_cpow_two_mul (iwasawaScale_pos g),
      show 2 * ((s₁ + s₂) / 2) = s₁ + s₂ by ring]
    ring
  rw [sharpRealAnalyticEisenstein_def, sharpRealAnalyticEisensteinOne_def,
    sharpRealAnalyticEisenstein_def, realAnalyticEisenstein_def, realAnalyticEisenstein_def,
    hs_eq, tsum_congr hterm, tsum_mul_left_of_ne_zero hdet_ne]
  ring

private noncomputable def latticeSummand (q : ℤ) (s : ℂ) (z : ℍ) (v : Fin 2 → ℤ) : ℂ :=
  if v = 0 then 0
  else (((v 0 : ℂ) * star (z : ℂ) + (v 1 : ℂ)) /
      (‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ : ℂ)) ^ q *
    (‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ : ℂ) ^ (-2 * s)

private lemma norm_latticeSummand (q : ℤ) (s : ℂ) (z : ℍ) (v : Fin 2 → ℤ) :
    ‖latticeSummand q s z v‖ =
      if v = 0 then 0 else ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ ^ (-2 * s.re) := by
  by_cases hv : v = 0
  · simp [latticeSummand, hv]
  · simp only [latticeSummand, hv, ↓reduceIte, norm_mul, norm_zpow, norm_div]
    have hw_ne : (v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ) ≠ 0 := by
      have hv' : (fun i : Fin 2 ↦ (v i : ℝ)) ≠ 0 := by
        intro h0
        apply hv
        ext i
        have hi := congrFun h0 i
        simp only [Pi.zero_apply, Int.cast_eq_zero] at hi
        exact hi
      simpa using UpperHalfPlane.linear_ne_zero z hv'
    have hnorm_pos : 0 < ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := norm_pos_iff.mpr hw_ne
    have hstar : ‖(v 0 : ℂ) * star (z : ℂ) + (v 1 : ℂ)‖ =
        ‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ := by
      have h1 : star ((v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)) =
          (v 0 : ℂ) * star (z : ℂ) + (v 1 : ℂ) := by simp
      rw [← h1, norm_star]
    have hunit : ‖(v 0 : ℂ) * star (z : ℂ) + (v 1 : ℂ)‖ /
        ‖((‖(v 0 : ℂ) * (z : ℂ) + (v 1 : ℂ)‖ : ℝ) : ℂ)‖ = 1 := by
      rw [hstar, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    rw [hunit, _root_.one_zpow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos]
    simp

private lemma summable_norm_latticeSummand {s : ℂ} (hs : 1 < s.re) (q : ℤ) (z : ℍ) :
    Summable fun v : Fin 2 → ℤ ↦ ‖latticeSummand q s z v‖ := by
  have hk : (2 : ℝ) < 2 * s.re := by linarith
  refine ((_root_.EisensteinSeries.summable_one_div_norm_rpow hk).mul_left
    (_root_.EisensteinSeries.r z ^ (-2 * s.re))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro v
  rw [norm_latticeSummand]
  split_ifs with hv
  · exact mul_nonneg (Real.rpow_nonneg (_root_.EisensteinSeries.r_pos z).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · simpa [neg_mul] using _root_.EisensteinSeries.summand_bound z (by linarith : 0 ≤ 2 * s.re) v

private lemma gammaSet_one_ne_zero {v : _root_.EisensteinSeries.gammaSet 1 1 0} : v.val ≠ 0 := by
  intro h0
  have hcop := (_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property
  rw [h0] at hcop
  simp [IsCoprime] at hcop

/-- Absolute summability of `realAnalyticEisenstein` on `1 < ((s₁ - s₂ + 1) / 2).re`. -/
theorem summable_norm_realAnalyticEisenstein (q : ℤ) {s₁ s₂ : ℂ}
    (hs : 1 < ((s₁ - s₂ + 1) / 2).re) (g : GL(2, ℝ)⁺) :
    Summable fun c : gammaInftyCosets ↦ ‖realAnalyticCharQuot q s₁ s₂ c g‖ := by
  set s := (s₁ - s₂ + 1) / 2
  set z : ℍ := g • UpperHalfPlane.I
  set C : ℂ := ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) * (iwasawaY g : ℂ) ^ s *
    (iwasawaRotFactor g) ^ q
  rw [← gammaInftyCosetEquivGammaSet.symm.summable_iff]
  have hle : ∀ v : _root_.EisensteinSeries.gammaSet 1 1 0,
      ‖realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetEquivGammaSet.symm v) g‖ =
        ‖C‖ * ‖latticeSummand q s z v.val‖ := by
    intro v
    set γ := Classical.choose
      (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
    have hγ : γ 1 0 = v.val 0 ∧ γ 1 1 = v.val 1 := Classical.choose_spec
      (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
    have hmk : gammaInftyCosetEquivGammaSet.symm v =
        Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ := rfl
    have hv0 : v.val ≠ 0 := gammaSet_one_ne_zero
    calc ‖realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetEquivGammaSet.symm v) g‖
        = ‖C * latticeSummand q s z v.val‖ := by
          congr 1
          rw [hmk, realAnalyticCharQuot_mk, realAnalyticChar_SL_mul, hγ.1, hγ.2]
          simp only [C, latticeSummand, hv0, ↓reduceIte, s, z]
          rw [show -(s₁ - s₂ + 1) = -2 * ((s₁ - s₂ + 1) / 2) by ring]
          ring
      _ = ‖C‖ * ‖latticeSummand q s z v.val‖ := norm_mul C _
  exact (((summable_norm_latticeSummand hs q z).subtype _).mul_left ‖C‖).congr
    fun v ↦ (hle v).symm

/-- Summability of `realAnalyticEisenstein` on `1 < ((s₁ - s₂ + 1) / 2).re`. -/
theorem summable_realAnalyticEisenstein (q : ℤ) {s₁ s₂ : ℂ}
    (hs : 1 < ((s₁ - s₂ + 1) / 2).re) (g : GL(2, ℝ)⁺) :
    Summable fun c : gammaInftyCosets ↦ realAnalyticCharQuot q s₁ s₂ c g :=
  (summable_norm_realAnalyticEisenstein q hs g).of_norm

/-- Lattice-sum representation of `sharpRealAnalyticEisenstein` over `ℤ² \ {0}` on
`1 < ((s₁ - s₂ + 1) / 2).re`. -/
theorem sharpRealAnalyticEisenstein_eq_tsum (q : ℤ) {s₁ s₂ : ℂ}
    (hs : 1 < ((s₁ - s₂ + 1) / 2).re) (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisenstein q s₁ s₂ g =
      ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
        (iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) * (iwasawaRotFactor g) ^ q *
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
          (((v.val 0 : ℂ) * star ((g • UpperHalfPlane.I : ℍ) : ℂ) + (v.val 1 : ℂ)) /
            (‖(v.val 0 : ℂ) * ((g • UpperHalfPlane.I : ℍ) : ℂ) + (v.val 1 : ℂ)‖ : ℂ)) ^ q *
          (‖(v.val 0 : ℂ) * ((g • UpperHalfPlane.I : ℍ) : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^
            (-(s₁ - s₂ + 1)) := by
  set s := (s₁ - s₂ + 1) / 2
  set z : ℍ := g • UpperHalfPlane.I
  set C : ℂ := ((g.val.det : ℝ) : ℂ) ^ ((s₁ + s₂) / 2) *
    (iwasawaY g : ℂ) ^ s * (iwasawaRotFactor g) ^ q
  have hs_ne : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  have h2s_re : 1 < (2 * s).re := by
    have : (2 * s).re = 2 * s.re := by simp
    linarith
  have hzeta : riemannZeta (s₁ - s₂ + 1) = ∑' n : ℕ, (n : ℂ) ^ (-2 * s) := by
    rw [show s₁ - s₂ + 1 = 2 * s by ring, zeta_eq_tsum_one_div_nat_cpow h2s_re]
    refine tsum_congr fun n ↦ ?_
    rw [one_div, ← Complex.cpow_neg, show -(2 * s) = -2 * s by ring]
  have hzeta_norm : Summable fun n : ℕ ↦ ‖(n : ℂ) ^ (-2 * s)‖ := by
    refine ((Complex.summable_one_div_nat_cpow.mpr h2s_re).norm).congr fun n ↦ ?_
    rw [one_div, ← Complex.cpow_neg, show -(2 * s) = -2 * s by ring]
  have hlat_norm : Summable fun v : _root_.EisensteinSeries.gammaSet 1 1 0 ↦
      ‖latticeSummand q s z v.val‖ :=
    (summable_norm_latticeSummand hs q z).subtype _
  have hlat_sub : Summable fun v : _root_.EisensteinSeries.gammaSet 1 1 0 ↦
      latticeSummand q s z v.val := hlat_norm.of_norm
  have heis : realAnalyticEisenstein q s₁ s₂ g =
      C * ∑' v : _root_.EisensteinSeries.gammaSet 1 1 0, latticeSummand q s z v.val := by
    rw [realAnalyticEisenstein_def, ← gammaInftyCosetEquivGammaSet.symm.tsum_eq,
      ← tsum_mul_left_of_ne_zero (c := C)]
    · refine tsum_congr fun v ↦ ?_
      set γ := Classical.choose
        (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
      have hγ : γ 1 0 = v.val 0 ∧ γ 1 1 = v.val 1 := Classical.choose_spec
        (((_root_.EisensteinSeries.mem_gammaSet_one v.val).mp v.property).exists_SL2_row 1)
      have hmk : gammaInftyCosetEquivGammaSet.symm v =
          Quotient.mk (MulAction.orbitRel gammaInftySL SL(2, ℤ)) γ := rfl
      have hv0 : v.val ≠ 0 := gammaSet_one_ne_zero
      change realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetEquivGammaSet.symm v) g =
        C * latticeSummand q s z v.val
      rw [hmk, realAnalyticCharQuot_mk, realAnalyticChar_SL_mul, hγ.1, hγ.2]
      simp only [C, latticeSummand, hv0, ↓reduceIte, s, z]
      rw [show -(s₁ - s₂ + 1) = -2 * ((s₁ - s₂ + 1) / 2) by ring]
      ring
    · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, _⟩
        exact g.prop.ne' (Complex.ofReal_eq_zero.mp h0)
      · rw [Ne, Complex.cpow_eq_zero_iff]
        rintro ⟨h0, _⟩
        exact (iwasawaY_pos g).ne' (Complex.ofReal_eq_zero.mp h0)
      · exact zpow_ne_zero q (iwasawaRotFactor_ne_zero g)
  have hprod :
      (∑' n : ℕ, (n : ℂ) ^ (-2 * s)) *
          (∑' v : _root_.EisensteinSeries.gammaSet 1 1 0, latticeSummand q s z v.val) =
        ∑' v : Fin 2 → ℤ, latticeSummand q s z v := by
    symm
    rw [← _root_.EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm.tsum_eq]
    simp_rw [_root_.EisensteinSeries.gammaSetDivGcdSigmaEquiv_symm_eq]
    have hsumm : Summable fun p : Σ r : ℕ, _root_.EisensteinSeries.gammaSet 1 r 0 ↦
        latticeSummand q s z p.2.val :=
      (_root_.EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr
        (summable_norm_latticeSummand hs q z).of_norm).congr fun _ ↦ rfl
    rw [Summable.tsum_sigma hsumm, tsum_mul_tsum_of_summable_norm hzeta_norm hlat_norm,
      Summable.tsum_prod' (summable_mul_of_summable_norm hzeta_norm hlat_norm)
        (fun b ↦ hlat_sub.mul_left ((b : ℂ) ^ (-2 * s)))]
    dsimp only
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have h2s_neg_ne : -2 * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne
      have h0 : ((0 : ℕ) : ℂ) ^ (-2 * s) = 0 := by rw [Nat.cast_zero, Complex.zero_cpow h2s_neg_ne]
      have hv_zero : ∀ v : _root_.EisensteinSeries.gammaSet 1 0 0,
          latticeSummand q s z v.val = 0 := fun v ↦ by
        have hv0 : v.val = 0 := by
          simpa using _root_.EisensteinSeries.gammaSet_eq_gcd_mul_divIntMap v.property
        simp [latticeSummand, hv0]
      rw [h0]
      simp_rw [zero_mul, hv_zero, tsum_zero]
    · have : NeZero n := ⟨hn⟩
      rw [← (_root_.EisensteinSeries.gammaSetDivGcdEquiv n).tsum_eq
        (fun u ↦ (n : ℂ) ^ (-2 * s) * latticeSummand q s z u.val)]
      refine tsum_congr fun v ↦ ?_
      set u := _root_.EisensteinSeries.gammaSetDivGcdEquiv n v
      have hu0 : u.val ≠ 0 := gammaSet_one_ne_zero
      have hv_eq : v.val = (n : ℤ) • u.val := by
        simpa [u] using _root_.EisensteinSeries.gammaSet_eq_gcd_mul_divIntMap v.property
      have hv0 : v.val ≠ 0 := by
        intro h0
        rw [hv_eq] at h0
        rcases smul_eq_zero.mp h0 with hn0 | hu0'
        · exact hn (Int.ofNat.inj hn0)
        · exact hu0 hu0'
      have hlin : (v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ) =
          (n : ℂ) * ((u.val 0 : ℂ) * (z : ℂ) + (u.val 1 : ℂ)) := by
        rw [hv_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hlin_star : (v.val 0 : ℂ) * star (z : ℂ) + (v.val 1 : ℂ) =
          (n : ℂ) * ((u.val 0 : ℂ) * star (z : ℂ) + (u.val 1 : ℂ)) := by
        rw [hv_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnorm_lin : ‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ =
          (n : ℝ) * ‖(u.val 0 : ℂ) * (z : ℂ) + (u.val 1 : ℂ)‖ := by
        rw [hlin, norm_mul, Complex.norm_natCast]
      have hu_norm_pos : 0 < ‖(u.val 0 : ℂ) * (z : ℂ) + (u.val 1 : ℂ)‖ := by
        refine norm_pos_iff.mpr ?_
        have hu_real : (fun i : Fin 2 ↦ (u.val i : ℝ)) ≠ 0 := by
          intro h0
          apply hu0
          ext i
          have hi := congrFun h0 i
          simp only [Pi.zero_apply, Int.cast_eq_zero] at hi
          exact hi
        simpa using UpperHalfPlane.linear_ne_zero z hu_real
      simp only [latticeSummand, hv0, ↓reduceIte, hu0, hlin_star, hnorm_lin]
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hn_pos.le,
        Complex.ofReal_natCast]
      have hdiv : ((n : ℂ) * ((u.val 0 : ℂ) * star (z : ℂ) + (u.val 1 : ℂ))) /
          ((n : ℂ) * (‖(u.val 0 : ℂ) * (z : ℂ) + (u.val 1 : ℂ)‖ : ℂ)) =
          ((u.val 0 : ℂ) * star (z : ℂ) + (u.val 1 : ℂ)) /
            (‖(u.val 0 : ℂ) * (z : ℂ) + (u.val 1 : ℂ)‖ : ℂ) := by
        have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn_c]
      rw [hdiv]
      ring
  have hsub : ∑' v : Fin 2 → ℤ, latticeSummand q s z v =
      ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (((v.val 0 : ℂ) * star (z : ℂ) + (v.val 1 : ℂ)) /
          (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ)) ^ q *
        (‖(v.val 0 : ℂ) * (z : ℂ) + (v.val 1 : ℂ)‖ : ℂ) ^ (-(s₁ - s₂ + 1)) := by
    refine (tsum_subtype_eq_of_support_subset (s := {v : Fin 2 → ℤ | v ≠ 0}) fun v hv ↦ ?_
      ).symm.trans (tsum_congr fun v ↦ ?_)
    · intro hv0
      simp [latticeSummand, hv0] at hv
    · have hv0 : v.val ≠ 0 := v.property
      simp only [latticeSummand, hv0, ↓reduceIte]
      rw [show -2 * s = -(s₁ - s₂ + 1) by dsimp [s]; ring]
  rw [sharpRealAnalyticEisenstein_def, heis, hzeta, ← mul_assoc, mul_comm _ C, mul_assoc C,
    hprod, hsub]

/-- Odd-`q` vanishing of `realAnalyticEisenstein` for all `s₁, s₂ : ℂ` and `g : GL(2, ℝ)⁺`. -/
theorem realAnalyticEisenstein_eq_zero_of_odd {q : ℤ} (hq : Odd q) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    realAnalyticEisenstein q s₁ s₂ g = 0 := by
  have hneg1 : (-1 : ℂ) ^ q = -1 := by
    obtain ⟨k, rfl⟩ := hq
    rw [zpow_add₀ (by norm_num), _root_.zpow_mul]
    norm_num
  have hinv : ∀ c : gammaInftyCosets,
      realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetMulRightEquiv (-1) c) g =
        -realAnalyticCharQuot q s₁ s₂ c g := by
    intro c
    refine Quotient.inductionOn (s := MulAction.orbitRel gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
    dsimp only [gammaInftyCosetMulRightEquiv, Equiv.coe_fn_mk]
    rw [gammaInftyCosetMulRight_mk, realAnalyticCharQuot_mk, realAnalyticCharQuot_mk]
    have hneg_cast : (↑((γ * (-1 : SL(2, ℤ)) : SL(2, ℤ)) : SL(2, ℝ)) : GL(2, ℝ)⁺) * g =
        -((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      simp
    rw [hneg_cast, realAnalyticChar_neg, hneg1, neg_one_mul]
  have hsum : realAnalyticEisenstein q s₁ s₂ g = -realAnalyticEisenstein q s₁ s₂ g := by
    calc realAnalyticEisenstein q s₁ s₂ g
        = ∑' c : gammaInftyCosets,
            realAnalyticCharQuot q s₁ s₂ (gammaInftyCosetMulRightEquiv (-1) c) g :=
          ((gammaInftyCosetMulRightEquiv (-1)).tsum_eq _).symm
      _ = ∑' c : gammaInftyCosets, -realAnalyticCharQuot q s₁ s₂ c g := tsum_congr hinv
      _ = -∑' c : gammaInftyCosets, realAnalyticCharQuot q s₁ s₂ c g := tsum_neg
      _ = -realAnalyticEisenstein q s₁ s₂ g := rfl
  have h2 : (2 : ℂ) * realAnalyticEisenstein q s₁ s₂ g = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Odd-`q` vanishing of `sharpRealAnalyticEisenstein` for all `s₁, s₂ : ℂ` and `g : GL(2, ℝ)⁺`. -/
theorem sharpRealAnalyticEisenstein_eq_zero_of_odd {q : ℤ} (hq : Odd q) (s₁ s₂ : ℂ)
    (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisenstein q s₁ s₂ g = 0 := by
  rw [sharpRealAnalyticEisenstein_def, realAnalyticEisenstein_eq_zero_of_odd hq, mul_zero]

/-- Rotation equivariance of `realAnalyticEisenstein`. -/
theorem realAnalyticEisenstein_mul_rotation (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) (φ : ℝ) :
    realAnalyticEisenstein q s₁ s₂ (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) =
      Complex.exp (q * φ * Complex.I) * realAnalyticEisenstein q s₁ s₂ g := by
  rw [realAnalyticEisenstein_def, realAnalyticEisenstein_def]
  simp_rw [realAnalyticCharQuot_mul_rotation]
  exact tsum_mul_left_of_ne_zero (Complex.exp_ne_zero _) _

/-- Rotation equivariance of `sharpRealAnalyticEisenstein`. -/
theorem sharpRealAnalyticEisenstein_mul_rotation (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) (φ : ℝ) :
    sharpRealAnalyticEisenstein q s₁ s₂ (g * ↑(Matrix.SpecialLinearGroup.rotation φ)) =
      Complex.exp (q * φ * Complex.I) * sharpRealAnalyticEisenstein q s₁ s₂ g := by
  rw [sharpRealAnalyticEisenstein_def, sharpRealAnalyticEisenstein_def,
    realAnalyticEisenstein_mul_rotation]
  ring

/-- Left `SL(2, ℤ)` invariance of `realAnalyticEisenstein`. -/
theorem realAnalyticEisenstein_SL_mul (q : ℤ) (s₁ s₂ : ℂ) (σ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    realAnalyticEisenstein q s₁ s₂ ((↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) =
      realAnalyticEisenstein q s₁ s₂ g := by
  rw [realAnalyticEisenstein_def, realAnalyticEisenstein_def]
  simp_rw [← realAnalyticCharQuot_mulRight]
  exact (gammaInftyCosetMulRightEquiv σ).tsum_eq (fun c ↦ realAnalyticCharQuot q s₁ s₂ c g)

/-- Left `SL(2, ℤ)` invariance of `sharpRealAnalyticEisenstein`. -/
theorem sharpRealAnalyticEisenstein_SL_mul (q : ℤ) (s₁ s₂ : ℂ) (σ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    sharpRealAnalyticEisenstein q s₁ s₂ ((↑(σ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) =
      sharpRealAnalyticEisenstein q s₁ s₂ g := by
  rw [sharpRealAnalyticEisenstein_def, sharpRealAnalyticEisenstein_def,
    realAnalyticEisenstein_SL_mul]

/-- Value `SL(2, ℤ)` invariance at `1`: `E.f_q(↑σ, s₁, s₂) = E.f_q(1, s₁, s₂)`. -/
theorem realAnalyticEisenstein_SL_eq_one (q : ℤ) (s₁ s₂ : ℂ) (σ : SL(2, ℤ)) :
    realAnalyticEisenstein q s₁ s₂ (↑σ : GL(2, ℝ)⁺) =
      realAnalyticEisenstein q s₁ s₂ 1 := by
  simpa using realAnalyticEisenstein_SL_mul q s₁ s₂ σ 1

/-- Value `SL(2, ℤ)` invariance at `1`: `E^♯.f_q(↑σ, s₁, s₂) = E^♯.f_q(1, s₁, s₂)`. -/
theorem sharpRealAnalyticEisenstein_SL_eq_one (q : ℤ) (s₁ s₂ : ℂ) (σ : SL(2, ℤ)) :
    sharpRealAnalyticEisenstein q s₁ s₂ (↑σ : GL(2, ℝ)⁺) =
      sharpRealAnalyticEisenstein q s₁ s₂ 1 := by
  rw [sharpRealAnalyticEisenstein_def, sharpRealAnalyticEisenstein_def,
    realAnalyticEisenstein_SL_eq_one]

/-- Vanishing of `realAnalyticEisenstein q s₁ s₂ 1` whenever `¬ (4 ∣ q)`
(covering both odd `q` and `q ≡ 2 [MOD 4]`). -/
theorem realAnalyticEisenstein_one_eq_zero_of_not_four_dvd {q : ℤ} (hq : ¬ (4 ∣ q))
    (s₁ s₂ : ℂ) :
    realAnalyticEisenstein q s₁ s₂ 1 = 0 := by
  have hS_rot : (↑(ModularGroup.S : SL(2, ℤ)) : GL(2, ℝ)⁺) =
      1 * (↑(Matrix.SpecialLinearGroup.rotation (-Real.pi / 2)) : GL(2, ℝ)⁺) := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
    · simp only [one_mul, SpecialLinearGroup.coe_GLPos_coe_GL_coe_matrix,
        SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply,
        Int.coe_castRingHom, SpecialLinearGroup.coe_rotation, neg_div, Real.cos_neg,
        Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, neg_neg]
      simp [ModularGroup.S]
  have hinv := realAnalyticEisenstein_SL_eq_one q s₁ s₂ ModularGroup.S
  rw [hS_rot, realAnalyticEisenstein_mul_rotation] at hinv
  have hexp_eq : Complex.exp ((q : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (-Complex.I) ^ q := by
    rw [mul_assoc, exp_intCast_mul]
    congr 1
    rw [Complex.exp_mul_I]
    simp [neg_div]
  rw [hexp_eq] at hinv
  have hne1 : (-Complex.I) ^ q ≠ 1 := by
    have h4 : (-Complex.I) ^ (4 : ℤ) = 1 := by
      rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
      norm_num [pow_succ]
    have hsplit : q = 4 * (q / 4) + q % 4 := by omega
    have hpow : (-Complex.I) ^ q = (-Complex.I) ^ (q % 4) := by
      conv_lhs => rw [hsplit]
      rw [zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero), _root_.zpow_mul, h4,
        _root_.one_zpow, one_mul]
    rw [hpow]
    have hmod_ne : q % 4 ≠ 0 := fun h0 ↦ hq (Int.dvd_of_emod_eq_zero h0)
    have hmod_lo : 0 ≤ q % 4 := Int.emod_nonneg q (by norm_num)
    have hmod_hi : q % 4 < 4 := Int.emod_lt_of_pos q (by norm_num)
    have hcases : q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hcases with h | h | h
    · rw [h, zpow_one]; norm_num [Complex.ext_iff]
    · rw [h, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; norm_num [Complex.ext_iff]
    · rw [h, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
      norm_num [pow_succ, Complex.ext_iff]
  have hzero : (1 - (-Complex.I) ^ q) * realAnalyticEisenstein q s₁ s₂ 1 = 0 := by
    linear_combination -hinv
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Vanishing of `sharpRealAnalyticEisenstein q s₁ s₂ 1` whenever `¬ (4 ∣ q)`
(covering both odd `q` and `q ≡ 2 [MOD 4]`). -/
theorem sharpRealAnalyticEisenstein_one_eq_zero_of_not_four_dvd {q : ℤ} (hq : ¬ (4 ∣ q))
    (s₁ s₂ : ℂ) :
    sharpRealAnalyticEisenstein q s₁ s₂ 1 = 0 := by
  rw [sharpRealAnalyticEisenstein_def, realAnalyticEisenstein_one_eq_zero_of_not_four_dvd hq,
    mul_zero]

/-- Non-vacuity witness: at `q = 0`, `s₁ = 2`, `s₂ = -2` (so `s = 5/2 > 1`),
`sharpRealAnalyticEisenstein 0 2 (-2) 1` is strictly positive as a real number, hence nonzero. -/
theorem sharpRealAnalyticEisenstein_zero_one_ne_zero :
    sharpRealAnalyticEisenstein 0 2 (-2) 1 ≠ 0 := by
  have hs : 1 < (((2 : ℂ) - (-2 : ℂ) + 1) / 2).re := by norm_num
  rw [sharpRealAnalyticEisenstein_eq_tsum 0 hs 1]
  simp only [OneMemClass.coe_one, map_one, Units.val_one,
    Complex.ofReal_one, Complex.one_cpow, iwasawaY_one, iwasawaRotFactor_one, zpow_zero,
    mul_one, one_mul, one_smul, UpperHalfPlane.coe_I]
  set f : {v : Fin 2 → ℤ // v ≠ 0} → ℝ :=
    fun v ↦ ‖(v.val 0 : ℂ) * Complex.I + (v.val 1 : ℂ)‖ ^ (-(5 : ℝ))
  have hf_sum : Summable f := by
    have hk : (2 : ℝ) < 5 := by norm_num
    refine (((_root_.EisensteinSeries.summable_one_div_norm_rpow hk).mul_left
      (_root_.EisensteinSeries.r UpperHalfPlane.I ^ (-(5 : ℝ)))).subtype _).of_nonneg_of_le
      (fun _ ↦ by positivity)
      (fun v ↦ _root_.EisensteinSeries.summand_bound UpperHalfPlane.I
        (by norm_num : (0 : ℝ) ≤ 5) v.val)
  have htsum_eq : ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
      (‖(v.val 0 : ℂ) * Complex.I + (v.val 1 : ℂ)‖ : ℂ) ^ (-((2 : ℂ) - (-2 : ℂ) + 1)) =
      ((∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun v ↦ ?_
    have hv_ne : (v.val 0 : ℂ) * Complex.I + (v.val 1 : ℂ) ≠ 0 := by
      have hv' : (fun i : Fin 2 ↦ (v.val i : ℝ)) ≠ 0 := by
        intro h0
        apply v.property
        ext i
        have hi := congrFun h0 i
        simp only [Pi.zero_apply, Int.cast_eq_zero] at hi
        exact hi
      simpa using UpperHalfPlane.linear_ne_zero UpperHalfPlane.I hv'
    have hnorm_pos : 0 < ‖(v.val 0 : ℂ) * Complex.I + (v.val 1 : ℂ)‖ := norm_pos_iff.mpr hv_ne
    rw [show -((2 : ℂ) - (-2 : ℂ) + 1) = ((-(5 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hnorm_pos.le]
  rw [htsum_eq, Ne, Complex.ofReal_eq_zero]
  have hpos : 0 < ∑' v : {v : Fin 2 → ℤ // v ≠ 0}, f v := by
    refine hf_sum.tsum_pos (fun v ↦ by positivity) ⟨![0, 1], by
      intro h0
      simpa using congrFun h0 1⟩ ?_
    simp [f]
  exact hpos.ne'

end ModularForm
